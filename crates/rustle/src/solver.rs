//! Asks Z3 whether a property holds for all inputs.

use crate::expr::{E, Env, Smt, applied};
use std::collections::{HashMap, HashSet, VecDeque};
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
        other => return Err(format!("Z3 did not decide: {other}")),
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
    let answers: Vec<OnceLock<Found>> = questions.iter().map(|_| OnceLock::new()).collect();
    let (next, stop) = (AtomicUsize::new(0), AtomicBool::new(false));
    let work = || {
        while !stop.load(Relaxed) {
            let i = next.fetch_add(1, Relaxed);
            let Some(question) = questions.get(i) else { break };
            let answer = find_or_recall(question, seconds);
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

/// For each goal, by its hash, the hashes of the others that the last proof of it used. Only a
/// hint: it makes no difference to what is proved.
static USED: LazyLock<Mutex<HashMap<u64, HashSet<u64>>>> = LazyLock::new(Default::default);
/// For how many goals they are kept. After that, only for these.
const MOST_HINTS: usize = 50_000;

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
    let mut answers: Vec<Option<Result<Answer, String>>> = goals.iter().map(|_| None).collect();
    let mut waiting: VecDeque<usize> = (0..goals.len()).collect();
    let mut running = 0;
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
            let (question, tell) = (property.not().to_smt(), tell.clone());
            scope.spawn(move || tell.send((i, find_or_recall(&question, seconds))));
            running += 1;
        }
        if running == 0 {
            break;
        }
        let (i, found): (usize, Found) = told.recv().expect("there is a sender");
        running -= 1;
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
                answers[i] = Some(Ok(Answer::Proven));
                continue;
            }
            Ok(Some(env)) => env,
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

    /// Z3 can't factor a product of two large primes in a second.
    #[test]
    fn what_is_too_hard_is_not_decided() {
        let factor = |name: &str| E::var(name, 32).zext(64);
        let product = E::konst(2_147_483_647 * 2_147_483_629, 64);
        let (x, y) = (factor("x"), factor("y"));
        let one = E::konst(1, 64);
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
