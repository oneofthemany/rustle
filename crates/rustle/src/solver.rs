//! Asks Z3 whether a property holds for all inputs.

use crate::expr::{Bin, E, Env, Op, Smt, applied};
use crate::ints::{Ints, translate};
use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::{Condvar, LazyLock, Mutex, OnceLock, mpsc};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed};
use std::time::Duration;

/// How many questions of one proof are asked at the same time.
const PARALLEL: usize = 4;

pub enum Answer {
    Proven,
    /// Values of the variables for which the property fails.
    Refuted(Env),
}

/// `$RUSTLE_Z3`, then the copy that `scripts/setup.sh` installs, then `PATH`.
fn z3_path() -> PathBuf {
    if let Some(path) = std::env::var_os("RUSTLE_Z3") {
        return path.into();
    }
    let local = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../.tools/z3/bin/z3");
    if local.exists() { local } else { "z3".into() }
}

/// Ways to ask Z3 the same question. The first is best for most, and the second finds
/// counterexamples that take the first one long.
const WAYS: [&str; 2] = [
    "(check-sat)",
    "(check-sat-using (then simplify propagate-values solve-eqs elim-uncnstr simplify smt))",
];
/// How long the first way has before the second one also starts.
const HEAD_START: Duration = Duration::from_millis(150);

/// How many more Z3s may run. With more than there are processors, all would be slower, and
/// some would run out of time.
static FREE: LazyLock<(Mutex<usize>, Condvar)> = LazyLock::new(|| {
    (Mutex::new(std::thread::available_parallelism().map_or(4, |n| n.get())), Condvar::new())
});

/// The right to run one Z3.
struct Permit;

impl Permit {
    fn wait() -> Permit {
        let mut free = FREE.1.wait_while(FREE.0.lock().unwrap(), |free| *free == 0).unwrap();
        *free -= 1;
        Permit
    }
    fn now() -> Option<Permit> {
        let mut free = FREE.0.lock().unwrap();
        *free = free.checked_sub(1)?;
        Some(Permit)
    }
}

impl Drop for Permit {
    fn drop(&mut self) {
        *FREE.0.lock().unwrap() += 1;
        FREE.1.notify_one();
    }
}

/// Z3's answer to `script`, and the values of `names` if that is "sat". It is the first clear
/// answer to one of `WAYS`, if there is one.
fn ask(script: &str, names: &[&str], seconds: u32) -> Result<(String, String), String> {
    let path = z3_path();
    let first_permit = Permit::wait();
    let mut second_permit = None;
    let (tell, told) = mpsc::channel();
    let answer = std::thread::scope(|scope| {
        let mut running: Vec<Child> = vec![];
        let mut start = |way: &'static str| {
            let mut child = Command::new(&path)
                .args(["-in", &format!("-T:{seconds}")])
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .spawn()
                .map_err(|e| format!("cannot run Z3 at {}: {e} (try scripts/setup.sh)", path.display()))?;
            let (to, from) = (child.stdin.take().unwrap(), child.stdout.take().unwrap());
            running.push(child);
            let tell = tell.clone();
            // Nobody listens any more if the other way was faster.
            scope.spawn(move || drop(tell.send(talk(to, from, script, way, names))));
            Ok::<(), String>(())
        };
        let mut wait_for_answer = || {
            start(WAYS[0])?;
            let mut first = told.recv_timeout(HEAD_START).ok().transpose()?;
            if first.as_ref().is_some_and(|(answer, _)| is_clear(answer)) {
                return Ok(first.unwrap());
            }
            // While others wait for a processor, this one goes on alone, unless it gave up.
            while first.is_none() && second_permit.is_none() {
                second_permit = Permit::now();
                if second_permit.is_none() {
                    first = told.recv_timeout(HEAD_START).ok().transpose()?;
                    if first.as_ref().is_some_and(|(answer, _)| is_clear(answer)) {
                        return Ok(first.unwrap());
                    }
                }
            }
            start(WAYS[1])?;
            if first.is_none() {
                first = Some(told.recv().map_err(|e| e.to_string())??);
                if first.as_ref().is_some_and(|(answer, _)| is_clear(answer)) {
                    return Ok(first.unwrap());
                }
            }
            told.recv().map_err(|e| e.to_string())?
        };
        let answer = wait_for_answer();
        for child in &mut running {
            // It fails for one that has ended.
            let _ = child.kill();
            child.wait().map_err(|e| e.to_string())?;
        }
        answer
    });
    drop((first_permit, second_permit));
    answer
}

fn is_clear(answer: &str) -> bool {
    matches!(answer, "sat" | "unsat")
}

/// Asks one running Z3.
fn talk(
    mut to: ChildStdin,
    from: ChildStdout,
    script: &str,
    way: &str,
    names: &[&str],
) -> Result<(String, String), String> {
    let mut from = BufReader::new(from);
    let (mut answer, mut values) = (String::new(), String::new());
    let mut talk = || {
        to.write_all(script.as_bytes())?;
        writeln!(to, "{way}")?;
        to.flush()?;
        from.read_line(&mut answer)?;
        if answer.trim() == "sat" && !names.is_empty() {
            writeln!(to, "(get-value ({}))", names.join(" "))?;
        }
        // It ends at "exit", so a missing "done" shows that it ended before.
        writeln!(to, "(echo \"done\")\n(exit)")?;
        to.flush()?;
        from.read_to_string(&mut values)
    };
    let talked = talk();
    understand(answer.trim(), values.trim_end(), talked.is_ok())
}

/// What Z3 said: its answer, and what came after it.
fn understand(answer: &str, rest: &str, is_complete: bool) -> Result<(String, String), String> {
    // Z3 goes on after an error, so an answer near one means nothing.
    let error = answer.contains("(error") || rest.contains("(error");
    // Its time can also run out between the answer and its end. That is not a clear answer.
    if !error && (answer == "timeout" || rest.ends_with("timeout")) {
        return Ok(("timeout".into(), String::new()));
    }
    match rest.strip_suffix("done") {
        Some(values) if is_complete && !error => Ok((answer.into(), values.into())),
        _ => Err(format!("Z3 failed: {answer} {rest}")),
    }
}

/// Reads `((name #x0f) (name #b1))`.
fn parse_values(text: &str) -> Option<HashMap<String, u128>> {
    let words: Vec<&str> = text
        .split(|c: char| c.is_whitespace() || c == '(' || c == ')')
        .filter(|w| !w.is_empty())
        .collect();
    words
        .chunks(2)
        .map(|pair| {
            let [name, value] = pair else { return None };
            let value = match value.strip_prefix("#x") {
                Some(hex) => u128::from_str_radix(hex, 16),
                None => u128::from_str_radix(value.strip_prefix("#b")?, 2),
            };
            Some((name.to_string(), value.ok()?))
        })
        .collect()
}

type Found = Result<Option<Env>, String>;
/// How an error starts when Z3 worked, but gave no clear answer.
const UNDECIDED: &str = "Z3 did not decide";

/// How long Z3 has for each question in integers, in milliseconds, how many rounds, and how
/// long the integer route may take in all before the question goes to bitvectors.
const INT_MS: u32 = 5000;
const ROUNDS: usize = 30;
const INT_TOTAL: Duration = Duration::from_secs(15);
/// How long it may take the first time, before the core method.
const FIRST_INTS: Duration = Duration::from_secs(3);
/// The same if it is known which operations matter.
const CORE_TOTAL: Duration = Duration::from_secs(45);
/// How many seconds bitvectors have for a question before integers. Most that they can answer
/// take them less than this, and many of those would use up all the time that integers have.
const FIRST_BITS: u32 = 1;

fn check(to: &mut ChildStdin, from: &mut BufReader<ChildStdout>, script: &str) -> Option<bool> {
    writeln!(to, "{script}(check-sat)").ok()?;
    to.flush().ok()?;
    let mut answer = String::new();
    from.read_line(&mut answer).ok()?;
    match answer.trim() {
        "unsat" => Some(true),
        "sat" | "unknown" => Some(false),
        _ => None,
    }
}

/// The numbers of the parts and of the operations that matter if no operation wraps, if the
/// question then cannot be true.
fn core(to: &mut ChildStdin, from: &mut BufReader<ChildStdout>, ints: &Ints) -> Option<Option<(Vec<usize>, Vec<usize>)>> {
    let mut script = String::from("(push)\n");
    (0..ints.ranges.len()).for_each(|r| script.push_str(&format!("(assert (! (not w!{r}) :named core-op-{r}))\n")));
    for (i, (part, _)) in ints.parts.iter().enumerate() {
        script.push_str(&format!("(assert (! {part} :named core-part-{i}))\n"));
    }
    if !check(to, from, &script)? {
        return Some(None);
    }
    writeln!(to, "(get-unsat-core)\n(pop)").ok()?;
    to.flush().ok()?;
    let mut names = String::new();
    while names.is_empty() || names.matches('(').count() > names.matches(')').count() {
        if from.read_line(&mut names).ok()? == 0 {
            return None;
        }
    }
    let (mut parts, mut ops) = (vec![], vec![]);
    for name in names.split(|c: char| c.is_whitespace() || c == '(' || c == ')').filter(|n| !n.is_empty()) {
        if let Some(i) = name.strip_prefix("core-part-") {
            parts.push(i.parse().ok()?);
        } else {
            ops.push(name.strip_prefix("core-op-")?.parse().ok()?);
        }
    }
    Some(Some((parts, ops)))
}

/// Whether the question that `ints` translates cannot be true, shown in integers with only the
/// operations that matter in range (decision d-64fe2d93). The others keep their switches open: a
/// bitvector model of the question is an integer model in which they wrap.
fn by_core(ints: &Ints) -> bool {
    let _permit = Permit::wait();
    let Ok(mut child) = Command::new(z3_path()).arg("-in").stdin(Stdio::piped()).stdout(Stdio::piped()).spawn() else {
        return false;
    };
    let (mut to, mut from) = (child.stdin.take().unwrap(), BufReader::new(child.stdout.take().unwrap()));
    let began = std::time::Instant::now();
    let mut rounds = || -> Option<bool> {
        writeln!(to, "(set-option :timeout {INT_MS})\n(set-option :produce-unsat-cores true)\n{}", ints.base).ok()?;
        let Some((core_parts, core_ops)) = core(&mut to, &mut from, ints)? else { return Some(false) };
        // To be in range means something only once those under it are.
        let needed: BTreeSet<usize> = core_ops.iter().flat_map(|r| &ints.ranges.get(*r).expect("an operation").1).copied().collect();
        let mut exact = vec![false; ints.ranges.len()];
        let mut open: Vec<usize> = needed.iter().copied().collect();
        while !open.is_empty() {
            let mut script = String::from("(push)\n");
            needed.iter().for_each(|r| script.push_str(&format!("(assert (not w!{r}))\n")));
            for (part, ops) in &ints.parts {
                if ops.iter().all(|o| exact[*o] || !needed.contains(o)) {
                    script.push_str(&format!("(assert {part})\n"));
                }
            }
            writeln!(to, "{script}").ok()?;
            let any = open.iter().map(|r| format!("(not {})", ints.ranges[*r].0)).collect::<Vec<_>>().join(" ");
            let all_held = check(&mut to, &mut from, &format!("(push)\n(assert (or false {any}))\n"))?;
            writeln!(to, "(pop)").ok()?;
            let mut held = vec![];
            for r in &open {
                if began.elapsed() > CORE_TOTAL {
                    return Some(false);
                }
                let one = |to: &mut ChildStdin, from: &mut BufReader<ChildStdout>| {
                    let is_in = check(to, from, &format!("(push)\n(assert (not {}))\n", ints.ranges[*r].0))?;
                    writeln!(to, "(pop)").ok()?;
                    Some(is_in)
                };
                if all_held || one(&mut to, &mut from)? {
                    held.push(*r);
                }
            }
            writeln!(to, "(pop)").ok()?;
            // In range, with every operation under it: operations come after those under them.
            for r in held {
                exact[r] = ints.ranges[r].1.iter().all(|o| *o == r || exact[*o]);
            }
            let before = open.len();
            open.retain(|r| !exact[*r]);
            if open.len() == before {
                return Some(false);
            }
        }
        let mut script = String::from("(push)\n");
        needed.iter().for_each(|r| script.push_str(&format!("(assert (not w!{r}))\n")));
        core_parts.iter().for_each(|i| script.push_str(&format!("(assert {})\n", ints.parts[*i].0)));
        check(&mut to, &mut from, &script)
    };
    let proven = rounds() == Some(true);
    let _ = child.kill();
    let _ = child.wait();
    if proven {
        INT_PROOFS.fetch_add(1, Relaxed);
    }
    proven
}

/// Whether the question that `ints` translates cannot be true, shown in integers in rounds
/// (see `ints`, decision d-c967f347). An unclear answer or an error is a no, and the question
/// is then asked in bitvectors.
fn in_integers(ints: &Ints, total: Duration) -> bool {
    let _permit = Permit::wait();
    let Ok(mut child) = Command::new(z3_path()).arg("-in").stdin(Stdio::piped()).stdout(Stdio::piped()).spawn() else {
        return false;
    };
    let (mut to, mut from) = (child.stdin.take().unwrap(), BufReader::new(child.stdout.take().unwrap()));
    let began = std::time::Instant::now();
    let mut rounds = || -> Option<bool> {
        writeln!(to, "(set-option :timeout {INT_MS})\n{}", ints.base).ok()?;
        let n = ints.ranges.len();
        let (mut exact, mut wrapped) = (vec![false; n], vec![false; n]);
        let trace = std::env::var_os("RUSTLE_INTS_TRACE");
        for _ in 0..ROUNDS {
            // Which operations wrap, and the parts whose operations are all exact.
            let mut script = String::from("(push)\n");
            for (r, w) in wrapped.iter().enumerate() {
                script.push_str(&if *w { format!("(assert w!{r})\n") } else { format!("(assert (not w!{r}))\n") });
            }
            for (part, ops) in &ints.parts {
                if ops.iter().all(|o| exact[*o]) {
                    script.push_str(&format!("(assert {part})\n"));
                }
            }
            if check(&mut to, &mut from, &script)? {
                return Some(true);
            }
            let open: Vec<usize> = (0..n).filter(|r| !exact[*r]).collect();
            let mut held = vec![false; n];
            if !open.is_empty() {
                let any = open.iter().map(|r| format!("(not {})", ints.ranges[*r].0)).collect::<Vec<_>>().join(" ");
                if check(&mut to, &mut from, &format!("(push)\n(assert (or false {any}))\n"))? {
                    open.iter().for_each(|r| held[*r] = true);
                    writeln!(to, "(pop)").ok()?;
                } else {
                    writeln!(to, "(pop)").ok()?;
                    for r in &open {
                        if began.elapsed() > total {
                            if trace.is_some() {
                                eprintln!("ints: out of time");
                            }
                            return Some(false);
                        }
                        let range = &ints.ranges[*r].0;
                        held[*r] = check(&mut to, &mut from, &format!("(push)\n(assert (not {range}))\n"))?;
                        writeln!(to, "(pop)").ok()?;
                    }
                }
            }
            // In range, with every operation under it: operations come after those under them.
            let below_exact = |r: usize, exact: &[bool]| ints.ranges[r].1.iter().all(|o| *o == r || exact[*o]);
            let mut new = false;
            for r in &open {
                if held[*r] && below_exact(*r, &exact) {
                    exact[*r] = true;
                    new = true;
                }
            }
            if !new {
                // The lowest operations not shown in range wrap, and are then exact (d-208584f2).
                let before = exact.clone();
                for r in &open {
                    if below_exact(*r, &before) {
                        (wrapped[*r], exact[*r], new) = (true, true, true);
                    }
                }
            }
            writeln!(to, "(pop)").ok()?;
            if !new {
                if trace.is_some() {
                    let wraps = wrapped.iter().filter(|w| **w).count();
                    let note = format!("sat with every operation exact, {wraps} of {n} wrapped, {:.1} s", began.elapsed().as_secs_f64());
                    eprintln!("ints: {note}");
                    INTS_NOTE.with(|n| *n.borrow_mut() = note);
                }
                return Some(false);
            }
        }
        if trace.is_some() {
            eprintln!("ints: out of rounds");
        }
        Some(false)
    };
    let proven = rounds() == Some(true);
    let _ = child.kill();
    let _ = child.wait();
    if proven {
        INT_PROOFS.fetch_add(1, Relaxed);
    }
    proven
}

/// How many questions were shown in integers.
static INT_PROOFS: AtomicUsize = AtomicUsize::new(0);
pub fn integer_proofs() -> usize {
    INT_PROOFS.load(Relaxed)
}

/// The answer to `question`, in integers if that shows it cannot be true.
fn find_either(ints: Option<&Ints>, question: &Smt, seconds: u32) -> Found {
    INTS_NOTE.with(|n| *n.borrow_mut() = if ints.is_none() { "not translated".into() } else { "timed out or failed".into() });
    let proven = |note: &str| {
        INTS_NOTE.with(|n| *n.borrow_mut() = note.into());
        Ok(None)
    };
    let Some(ints) = ints else { return find_or_recall(question, seconds) };
    if let Ok(answer) = find_or_recall(question, seconds.min(FIRST_BITS)) {
        return Ok(answer);
    }
    if in_integers(ints, FIRST_INTS) {
        return proven("proven");
    }
    if by_core(ints) {
        return proven("proven by the core");
    }
    if in_integers(ints, INT_TOTAL) { proven("proven") } else { find_or_recall(question, seconds) }
}

thread_local! {
    /// For the trace: what the integers said about the last question this thread asked.
    static INTS_NOTE: std::cell::RefCell<String> = const { std::cell::RefCell::new(String::new()) };
}

static FAILURE: OnceLock<String> = OnceLock::new();

/// Why Z3 could not be run, or broke down, the first time that it did. Running out of time
/// does not count. After this, that something was not proven says nothing about it.
pub fn failure() -> Option<&'static String> {
    FAILURE.get()
}

/// Answers to earlier questions, by their whole text, with the time that Z3 had. Similar
/// programs often lead to the same question.
static ANSWERS: LazyLock<Mutex<HashMap<String, (Found, u32)>>> = LazyLock::new(Default::default);
/// How many of them are kept. After that, only these are.
const MOST_ANSWERS: usize = 5_000;

/// `find`, unless the answer is known.
fn find_or_recall(question: &Smt, seconds: u32) -> Found {
    if let Some((answer, had)) = ANSWERS.lock().unwrap().get(&question.text)
        && (answer.is_ok() || *had >= seconds)
    {
        return answer.clone();
    }
    let answer = find(question, seconds);
    let mut answers = ANSWERS.lock().unwrap();
    if answers.len() < MOST_ANSWERS || answers.contains_key(&question.text) {
        answers.insert(question.text.clone(), (answer.clone(), seconds));
    }
    answer
}

/// Asks for values that make `question` true. `None` if there are none.
/// An answer other than a clear yes or no is an error, never a proof.
fn find(question: &Smt, seconds: u32) -> Found {
    let Smt { text, vars, apps } = question;
    let mut names: Vec<&str> = vars.iter().map(String::as_str).collect();
    names.extend(apps.iter().flat_map(|(_, argument, result)| [argument.as_str(), result]));
    // A variable may also be an argument.
    names.sort_unstable();
    names.dedup();
    let (answer, values) = ask(text, &names, seconds).inspect_err(|e| {
        FAILURE.get_or_init(|| e.clone());
    })?;
    match answer.as_str() {
        "unsat" => return Ok(None),
        "sat" => {}
        other => return Err(format!("{UNDECIDED}: {other}")),
    }
    let values = parse_values(&values).ok_or_else(|| format!("cannot read Z3's model: {values}"))?;
    let known = |name: &String| values.get(name).copied().ok_or("Z3's model is incomplete");
    let mut env = Env::new();
    for name in vars {
        env.insert(name.clone(), known(name)?);
    }
    for (function, argument, result) in apps {
        env.insert(applied(function, known(argument)?), known(result)?);
    }
    Ok(Some(env))
}

/// Decides whether each property (1 bit wide) is true for every value of its variables.
/// Gives the first counterexample that it finds, if any.
fn prove_each(properties: &[E], seconds: u32) -> Result<Answer, String> {
    let questions: Vec<Smt> = properties.iter().map(|p| p.not().to_smt()).collect();
    let ints: Vec<Option<Ints>> = properties.iter().map(|p| translate(&p.not())).collect();
    let answers: Vec<OnceLock<Found>> = questions.iter().map(|_| OnceLock::new()).collect();
    let (next, stop) = (AtomicUsize::new(0), AtomicBool::new(false));
    let work = || {
        while !stop.load(Relaxed) {
            let i = next.fetch_add(1, Relaxed);
            let Some(question) = questions.get(i) else { break };
            let answer = find_either(ints[i].as_ref(), question, seconds);
            if !matches!(answer, Ok(None)) {
                stop.store(true, Relaxed);
            }
            answers[i].set(answer).expect("each question is asked once");
        }
    };
    if questions.len() == 1 {
        work();
    } else {
        std::thread::scope(|s| (0..PARALLEL.min(questions.len())).for_each(|_| drop(s.spawn(work))));
    }
    let mut failed = None;
    let mut missing = false;
    for (property, answer) in properties.iter().zip(answers) {
        match answer.into_inner() {
            Some(Ok(None)) => {}
            // Replay it, which checks our translation to SMT-LIB.
            Some(Ok(Some(env))) => match property.eval(&env) {
                Some(0) => return Ok(Answer::Refuted(env)),
                _ => return Err("Z3's counterexample does not replay, which is a bug in Rustle".into()),
            },
            Some(Err(e)) => failed = Some(e),
            None => missing = true,
        }
    }
    match failed {
        Some(e) => Err(e),
        None if missing => Err("not every question was asked, which is a bug in Rustle".into()),
        None => Ok(Answer::Proven),
    }
}

/// Decides whether `property` (1 bit wide) is true for every value of its variables.
pub fn prove(property: &E, seconds: u32) -> Result<Answer, String> {
    if property.as_const() == Some(1) {
        return Ok(Answer::Proven);
    }
    prove_each(std::slice::from_ref(property), seconds)
}

/// Decides whether `given` implies every one of `goals`. If that is too hard to answer at
/// once, this asks about each of them.
pub fn prove_all(given: &E, goals: &[E], seconds: u32) -> Result<Answer, String> {
    let goals: Vec<&E> = goals.iter().filter(|g| g.as_const() != Some(1)).collect();
    let all = goals.iter().fold(E::bool(true), |all, g| all.and(g));
    if goals.len() < 2 {
        return prove(&given.implies(&all), seconds);
    }
    if let Ok(answer) = prove(&given.implies(&all), 1) {
        return Ok(answer);
    }
    let each: Vec<E> = goals.iter().map(|goal| given.implies(goal)).collect();
    prove_each(&each, seconds)
}

/// What may be used to prove something.
#[derive(Clone)]
pub struct Given {
    pub always: E,
    /// These are true too, but there may be many, and few of them matter to each goal.
    pub others: Vec<E>,
}

/// How many of the others are added at a time.
const STEP: usize = 8;
/// How often a goal is started again after time ran out, each time with another seed. Which
/// counterexamples Z3 gives decides which others are added, and some of those make a question
/// that takes minutes instead of seconds (decision d-64fe2d93).
const NEW_TRIES: usize = 3;

/// For each goal, by its hash, the hashes of the others that the last proof of it used. Only a
/// hint: it makes no difference to what is proved.
static USED: LazyLock<Mutex<HashMap<u64, HashSet<u64>>>> = LazyLock::new(Default::default);
/// For how many goals they are kept. After that, only for these.
const MOST_HINTS: usize = 50_000;

/// A goal, and what it was proven from.
struct Shown {
    goal: E,
    premises: Vec<E>,
}

thread_local! {
    /// The last proofs of each goal, by its hash. The goal still follows when more is given, so a
    /// proof counts again as long as all of its premises are given (decision d-64fe2d93).
    static SHOWN: std::cell::RefCell<HashMap<u64, VecDeque<Shown>>> = std::cell::RefCell::default();
}
/// How many proofs are kept of each goal.
const MOST_SHOWN: usize = 4;

/// What has to be true for `e` to be.
fn parts(e: &E, out: &mut Vec<E>) {
    match e.op() {
        Op::Bin(Bin::And, a, b) if e.width() == 1 => {
            parts(a, out);
            parts(b, out);
        }
        _ => out.push(e.clone()),
    }
}

fn is_among(e: &E, given: &HashMap<u64, Vec<E>>) -> bool {
    given.get(&e.hash()).is_some_and(|same| same.iter().any(|g| g.is_built_like(e)))
}

/// Whether `goal` was proven before from premises that are all in `given`.
fn is_shown(goal: &E, given: &HashMap<u64, Vec<E>>) -> bool {
    SHOWN.with_borrow(|shown| {
        shown.get(&goal.hash()).is_some_and(|proofs| proofs.iter().any(|s| s.goal.is_built_like(goal) && s.premises.iter().all(|p| is_among(p, given))))
    })
}

fn remember(goal: &E, premises: Vec<E>) {
    SHOWN.with_borrow_mut(|shown| {
        if shown.len() < MOST_HINTS || shown.contains_key(&goal.hash()) {
            let proofs = shown.entry(goal.hash()).or_default();
            proofs.push_front(Shown { goal: goal.clone(), premises });
            proofs.truncate(MOST_SHOWN);
        }
    })
}

/// Decides about each goal whether it follows from what is given. This starts with few of the
/// others, and adds those that a counterexample gets wrong, until there is a proof, which
/// is as good as one with all of them, or a counterexample that gets everything right.
/// If `stop`, the rest is left undecided after the first goal that fails.
pub fn prove_goals(given: &Given, goals: &[E], seconds: u32, stop: bool) -> Vec<Result<Answer, String>> {
    let Given { always, others } = given;
    let key = |i: usize| goals[i].hash();
    let mut chosen: Vec<Vec<usize>> = (0..goals.len())
        .map(|i| {
            let used = USED.lock().unwrap();
            let hint = |other: &usize| used.get(&key(i)).is_some_and(|hint| hint.contains(&others[*other].hash()));
            (0..others.len()).filter(hint).collect()
        })
        .collect();
    let property = |i: usize, chosen: &[usize]| {
        chosen.iter().fold(always.clone(), |all, other| all.and(&others[*other])).implies(&goals[i])
    };
    let mut always_parts = vec![];
    parts(always, &mut always_parts);
    let mut by_hash: HashMap<u64, Vec<E>> = HashMap::new();
    for e in always_parts.iter().chain(others) {
        by_hash.entry(e.hash()).or_default().push(e.clone());
    }
    let mut answers: Vec<Option<Result<Answer, String>>> =
        goals.iter().map(|g| is_shown(g, &by_hash).then_some(Ok(Answer::Proven))).collect();
    let recalled = answers.iter().flatten().count();
    let mut waiting: VecDeque<usize> = (0..goals.len()).collect();
    let mut running = 0;
    let mut tries = vec![0; goals.len()];
    // For the trace: how often Z3 was asked about each goal, and for how long in all.
    let (mut asked, mut spent) = (vec![0usize; goals.len()], vec![0f64; goals.len()]);
    let mut notes = vec![String::new(); goals.len()];
    let (tell, told) = mpsc::channel();
    std::thread::scope(|scope| loop {
        while running < PARALLEL
            && let Some(i) = waiting.pop_front()
        {
            if answers[i].is_some() {
                continue;
            }
            let property = property(i, &chosen[i]);
            if property.as_const() == Some(1) {
                answers[i] = Some(Ok(Answer::Proven));
                continue;
            }
            let (mut question, tell) = (property.not().to_smt(), tell.clone());
            if let seed @ 1.. = tries[i] {
                question.text = format!("(set-option :smt.random_seed {seed})\n(set-option :sat.random_seed {seed})\n{}", question.text);
            }
            let ints = translate(&property.not());
            scope.spawn(move || {
                let began = std::time::Instant::now();
                let found = find_either(ints.as_ref(), &question, seconds);
                let note = INTS_NOTE.with(|n| n.borrow().clone());
                tell.send((i, found, began.elapsed().as_secs_f64(), note))
            });
            running += 1;
        }
        if running == 0 {
            break;
        }
        let (i, found, took, note): (usize, Found, f64, String) = told.recv().expect("there is a sender");
        notes[i] = note;
        running -= 1;
        asked[i] += 1;
        spent[i] += took;
        if answers[i].is_some() {
            continue;
        }
        let mut env = match found {
            Ok(None) => {
                let used = chosen[i].iter().map(|other| others[*other].hash()).collect();
                let mut hints = USED.lock().unwrap();
                if hints.len() < MOST_HINTS || hints.contains_key(&key(i)) {
                    hints.insert(key(i), used);
                }
                remember(&goals[i], always_parts.iter().chain(chosen[i].iter().map(|other| &others[*other])).cloned().collect());
                answers[i] = Some(Ok(Answer::Proven));
                continue;
            }
            Ok(Some(env)) => env,
            Err(e) if e.starts_with(UNDECIDED) && tries[i] < NEW_TRIES => {
                tries[i] += 1;
                chosen[i].clear();
                waiting.push_front(i);
                continue;
            }
            Err(e) => {
                answers[i] = Some(Err(e));
                if stop {
                    waiting.clear();
                }
                continue;
            }
        };
        // Replay it, which checks our translation to SMT-LIB.
        if property(i, &chosen[i]).eval(&env) != Some(0) {
            answers[i] = Some(Err("Z3's counterexample does not replay, which is a bug in Rustle".into()));
            continue;
        }
        let values = E::eval_filling(others, &mut env);
        let wrong: Vec<usize> = (0..others.len()).filter(|other| values[*other] == 0).collect();
        if !wrong.is_empty() {
            // Some from everywhere, since those near each other say much the same.
            chosen[i].extend(wrong.iter().step_by(wrong.len().div_ceil(STEP)));
            waiting.push_front(i);
            continue;
        }
        // It gets everything right that is given, so it counts for the other goals as well.
        let all: Vec<E> = std::iter::once(always).chain(goals).cloned().collect();
        let values = E::eval_filling(&all, &mut env);
        for (answer, value) in answers.iter_mut().zip(&values[1..]) {
            if values[0] == 1 && *value == 0 && answer.is_none() {
                *answer = Some(Ok(Answer::Refuted(env.clone())));
            }
        }
        if stop {
            waiting.clear();
        }
    });
    if std::env::var_os("RUSTLE_TRACE").is_some() {
        if recalled > 0 {
            eprintln!("    {recalled} of {} goals proven before", goals.len());
        }
        for i in (0..goals.len()).filter(|i| spent[*i] >= 2.0) {
            let how = match &answers[i] {
                Some(Ok(Answer::Proven)) => "proven".to_string(),
                Some(Ok(Answer::Refuted(_))) => "refuted".to_string(),
                Some(Err(why)) => why.clone(),
                None => "undecided".to_string(),
            };
            eprintln!("    goal {i}: {how}, asked {} times, {:.1} s, with {} of {} given, {} new tries; integers last: {}", asked[i], spent[i], chosen[i].len(), others.len(), tries[i], notes[i]);
        }
    }
    let missing = || Err("it was not decided whether this is right".to_string());
    answers.into_iter().map(|a| a.unwrap_or_else(missing)).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::expr::Bin;

    fn nothing_given() -> Given {
        Given { always: E::bool(true), others: vec![] }
    }

    /// Random questions about two 8-bit values, one seen unsigned and one signed, with
    /// additions and shifts that may wrap. Each is tried with all 65536 values: a question that
    /// can be true must never be shown in integers not to be, and some that cannot be are.
    #[test]
    fn integers_prove_nothing_false() {
        let mut seed: u64 = 0x2545_f491_4f6c_dd1d;
        let mut next = |n: u64| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (seed >> 33) % n
        };
        fn value(depth: u32, next: &mut dyn FnMut(u64) -> u64) -> E {
            let leaf = |next: &mut dyn FnMut(u64) -> u64| match next(3) {
                0 => E::var("arg0", 8),
                1 => E::var("x", 8),
                _ => E::konst([0, 1, 2, 3, 4, 100, 127, 128, 200, 255][next(10) as usize], 8),
            };
            if depth == 0 {
                return leaf(next);
            }
            let a = value(depth - 1, next);
            match next(12) {
                11 => a.bits(2, 4).concat(&value(depth - 1, next).low(4)),
                0 | 1 => a.add(&value(depth - 1, next)),
                2 => a.sub(&value(depth - 1, next)),
                3 => a.shift(Bin::Shl, 1 + next(3) as u32),
                4 => a.shift(Bin::Lshr, 1 + next(3) as u32),
                5 => a.shift(Bin::Ashr, 1 + next(3) as u32),
                6 => a.and(&E::konst([1, 3, 7, 15, 127][next(5) as usize], 8)),
                7 => a.bin(Bin::Mul, &E::konst([2, 3, 255, 5][next(4) as usize], 8)),
                8 => a.not(),
                9 => a.low(4).zext(8),
                _ => a.low(4).sext(8),
            }
        }
        fn test(next: &mut dyn FnMut(u64) -> u64) -> E {
            let (a, b) = (value(2, next), value(2, next));
            match next(4) {
                0 => a.ult(&b),
                1 => a.slt(&b),
                2 => a.eq(&b),
                _ => a.eq(&b).not(),
            }
        }
        let (mut proven, mut impossible, mut by_cores) = (0, 0, 0);
        for _ in 0..400 {
            let parts = 1 + next(3);
            let question = (0..parts).fold(E::bool(true), |q, _| q.and(&test(&mut next)));
            let can_be_true = (0..65536u128).any(|v| {
                let env: Env = [("arg0".to_string(), v & 255), ("x".to_string(), v >> 8)].into();
                question.eval(&env) == Some(1)
            });
            impossible += !can_be_true as usize;
            let ints = translate(&question);
            let core = ints.as_ref().is_some_and(by_core);
            by_cores += core as usize;
            if core || ints.as_ref().is_some_and(|ints| in_integers(ints, INT_TOTAL)) {
                assert!(!can_be_true, "shown impossible in integers but can be true: {question:?}");
                proven += 1;
            }
        }
        eprintln!("{proven} of {impossible} impossible questions of 400 shown in integers, {by_cores} by their cores");
        assert!(by_cores > 5, "only {by_cores} shown by their cores");
        assert!(proven > 10, "only {proven} of {impossible} impossible questions shown in integers");
    }

    #[test]
    fn only_a_complete_answer_counts() {
        let answer = |answer, rest, is_complete| understand(answer, rest, is_complete).map(|(answer, _)| answer);
        assert_eq!(answer("unsat", "done", true).unwrap(), "unsat");
        assert_eq!(answer("timeout", "", false).unwrap(), "timeout");
        assert_eq!(answer("unsat", "done\ntimeout", true).unwrap(), "timeout");
        assert_eq!(answer("unsat", "timeout", true).unwrap(), "timeout");
        for (first, rest, is_complete) in [
            ("unsat", "", true),
            ("unsat", "done", false),
            ("unsat", "(error \"no\")\ndone", true),
            ("(error \"no\")", "unsat\ndone", true),
            ("unsat", "(error \"no\")\ntimeout", true),
            ("", "", true),
        ] {
            assert!(answer(first, rest, is_complete).is_err(), "{first} {rest}");
        }
    }

    /// A proof counts again if all of its premises are given again, and only then.
    #[test]
    fn a_proof_needs_its_premises_again() {
        let (x, y, z) = (E::var("x", 64), E::var("y", 64), E::var("z", 64));
        let less = |a: &E, b: &E| a.ult(b);
        let is_proven = |always: &E, others: &[E], goal: &E| {
            let given = Given { always: always.clone(), others: others.to_vec() };
            matches!(prove_goals(&given, std::slice::from_ref(goal), 10, false)[0], Ok(Answer::Proven))
        };
        let shown = |always: &E, others: &[E], goal: &E| {
            let (mut all, mut given) = (others.to_vec(), HashMap::<u64, Vec<E>>::new());
            parts(always, &mut all);
            all.into_iter().for_each(|e| given.entry(e.hash()).or_default().push(e));
            is_shown(goal, &given)
        };
        let (none, more) = (E::bool(true), less(&z, &E::konst(9, 64)));
        let goal = less(&x, &z);
        assert!(!shown(&less(&x, &y), &[less(&y, &z)], &goal));
        assert!(is_proven(&less(&x, &y), &[less(&y, &z)], &goal));
        // With all of its premises, wherever they are and whatever else there is.
        assert!(shown(&less(&x, &y).and(&more), &[less(&y, &z)], &goal));
        assert!(shown(&none, &[more.clone(), less(&y, &z), less(&x, &y)], &goal));
        // Without one of them, with another in its place, and for other goals.
        let y_most = E::konst(5, 64).ult(&y);
        for (always, others, goal) in [
            (less(&x, &y), vec![more.clone()], goal.clone()),
            (none.clone(), vec![less(&y, &z)], goal.clone()),
            (less(&x, &y), vec![less(&z, &y)], goal.clone()),
            (less(&x, &y), vec![y_most], goal.clone()),
            (less(&x, &y), vec![less(&y, &z)], less(&z, &x)),
            (less(&x, &y), vec![less(&y, &z)], less(&x, &E::konst(3, 64))),
        ] {
            assert!(!shown(&always, &others, &goal));
            assert!(!is_proven(&always, &others, &goal));
        }
    }

    /// Z3 can't factor a product of two large primes in a second, with any of the seeds.
    #[test]
    fn what_is_too_hard_is_not_decided() {
        let factor = |name: &str| E::var(name, 62).zext(124);
        let product = E::konst(((1 << 61) - 1) * ((1 << 59) - 55), 124);
        let (x, y) = (factor("x"), factor("y"));
        let one = E::konst(1, 124);
        let is_prime = x.bin(Bin::Mul, &y).eq(&product).and(&one.ult(&x)).and(&one.ult(&y)).not();
        for stop in [false, true] {
            let answers = prove_goals(&nothing_given(), std::slice::from_ref(&is_prime), 1, stop);
            assert!(answers[0].is_err(), "stop: {stop}");
        }
    }

    /// After one goal fails, those that were never asked about are not decided.
    #[test]
    fn what_is_not_asked_is_not_decided() {
        // Each is wrong for one value of its own variable.
        let goals: Vec<E> = (0..50).map(|i| E::var(format!("v{i}"), 64).eq(&E::konst(5, 64)).not()).collect();
        let answers = prove_goals(&nothing_given(), &goals, 10, true);
        assert!(answers.iter().all(|a| !matches!(a, Ok(Answer::Proven))));
        assert!(answers.iter().any(|a| a.is_err()));
    }
}
