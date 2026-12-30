//! The two theorems: code meets its spec, and two binaries agree.

use crate::arch::{Arch, State, memory};
use crate::code::Code;
use crate::exec::{self, End, Halt, Instances, Loops, Path};
use crate::expr::{E, Env};
use crate::loops;
use crate::property;
use crate::solver::{self, Answer};
use crate::specs::{Call, Param, Spec, len_name, value_name};
use std::cell::RefCell;
use std::collections::BTreeSet;
use std::rc::Rc;
use std::sync::Arc;
use std::ops::RangeInclusive;

pub enum Verdict {
    Proven,
    /// Arguments for which it is wrong (the addresses, for references), the same call as
    /// Rust would write it, and why it is wrong.
    Refuted { args: Vec<u128>, call: String, why: String },
    /// It could not be checked, which is not a pass.
    Rejected(String),
}

/// How long Z3 may take for each question.
pub const SECONDS: u32 = 60;

/// Any address in lent memory. What a function leaves there is compared at this one, and
/// so at all.
const SOMEWHERE: &str = "somewhere";

/// A function, and an arbitrary call of it.
pub struct Problem<'a> {
    pub arch: Arch,
    pub code: &'a Code,
    pub instances: Rc<RefCell<Instances>>,
    pub spec: &'static Spec,
    pub call: Call,
    pub entry: State,
}

impl<'a> Problem<'a> {
    /// `prefix` names the garbage in registers and memory, which two programs must not share.
    pub fn new(arch: Arch, code: &'a Code, spec: &'static Spec, prefix: &str) -> Problem<'a> {
        let call = Call::unknown(spec);
        let mut entry = entry_state(arch, &call, prefix);
        entry.program = code.program.clone();
        let mut instances = Instances::new(code);
        // Only the proof of a property knows what such a call does.
        instances.contract = spec.property.is_some();
        let instances = Rc::new(RefCell::new(instances));
        Problem { arch, code, instances, spec, call, entry }
    }

    /// The same, for the calls in which this much is known.
    pub fn assign(&self, env: &Rc<Env>) -> Problem<'a> {
        let call = self.call.assign(env);
        let mut entry = self.entry.clone();
        entry.regs.iter_mut().for_each(|r| *r = r.assign(env));
        entry.lent.regions = Rc::new(regions(&call));
        Problem { call, entry, instances: self.instances.clone(), ..*self }
    }

    pub fn run(&self, from: (u64, State), loops: Loops) -> Result<Vec<Path>, Halt> {
        exec::run(self.arch, &self.instances, &self.entry, from, loops)
    }

    pub fn describe(&self, pc: u64) -> String {
        self.instances.borrow().describe(pc)
    }

    pub fn result(&self, state: &State) -> E {
        state.regs[self.arch.return_reg()].low(self.spec.ret.max(1))
    }

    /// Whether a path ends in a correct return to the caller, apart from the result.
    pub fn behaves(&self, path: &Path) -> E {
        let End::Return { valid } = &path.end else { return E::bool(false) };
        // Only the proof of a property knows what a call of the function to itself does.
        if self.spec.property.is_none() && !path.state.recursions.is_empty() {
            return E::bool(false);
        }
        let (end, entry) = (&path.state, &self.entry);
        let ok = self.arch.callee_saved().iter().fold(valid.clone(), |ok, &r| ok.and(&end.regs[r].eq(&entry.regs[r])));
        self.arch.callee_saved_vectors().fold(ok, |ok, r| {
            ok.and(&end.vectors[r].low(64).eq(&entry.vectors[r].low(64)))
        })
    }

    /// What makes a path right: it returns to its caller, with the right result and memory.
    pub fn rights(&self, path: &Path) -> Vec<E> {
        if self.spec.property.is_some() {
            return property::rights(self, path);
        }
        let behaves = self.behaves(path);
        if !matches!(path.end, End::Return { .. }) {
            return vec![behaves];
        }
        let mut all = vec![behaves];
        all.extend(self.memory_goals(&path.state, None));
        if self.spec.ret != 0 {
            all.push(self.result(&path.state).equals(&(self.spec.result)(&self.call)));
        }
        all
    }

    /// What every call guarantees, as far as it matters to these paths.
    pub fn guarantees(&self, paths: &[Path]) -> E {
        let guarantees = self.call.guarantees();
        let calls_itself = paths.iter().any(|path| !path.state.recursions.is_empty());
        // Few functions compare an address on the stack with anything.
        // A function that calls itself is assumed to have more room, but only its calls need
        // that, which `property` shows from this. Less to assume is as sound, and faster.
        if calls_itself || paths.iter().any(|path| self.entry.is_about_stack(&path.cond)) {
            guarantees.and(&self.entry.frame_is_free(&self.entry.lent.regions, false))
        } else {
            guarantees
        }
    }

    /// Whether every path is right, as far as the solver can tell.
    fn all_right(&self, paths: &[Path], seconds: u32) -> Result<Answer, String> {
        let goals = |p: &Path| self.rights(p).into_iter().map(|g| p.cond.implies(&g)).collect::<Vec<_>>();
        let goals: Vec<E> = paths.iter().flat_map(goals).collect();
        solver::prove_all(&self.guarantees(paths), &goals, seconds)
    }

    /// What makes the contents of lent memory right, once `done` elements are finished, or
    /// all of them. There is one goal for each byte that was written, and one for the rest.
    pub fn memory_goals(&self, state: &State, done: Option<&E>) -> Vec<E> {
        if !self.writes_memory() {
            return vec![];
        }
        let right = |at: &E| state.lent.byte(at).eq(&self.spec.memory(&self.call, done, at));
        let written = state.lent.written();
        let mut goals: Vec<E> = written.iter().map(right).collect();
        let at = E::var(SOMEWHERE, 64);
        goals.push(state.lent.is_untouched(&at).implies(&state.lent.first(&at).eq(&self.spec.memory(&self.call, done, &at))));
        goals
    }
    /// If nothing lent is mutable, any write is a fault, and memory stays as it is.
    pub fn writes_memory(&self) -> bool {
        self.call.pointers().any(|(_, p)| p.is_mutable())
    }

    /// Decides whether all paths of a function that doesn't loop are right.
    fn decide(&self, paths: &[Path]) -> Verdict {
        match self.all_right(paths, SECONDS) {
            Ok(Answer::Proven) => Verdict::Proven,
            Ok(Answer::Refuted(env)) => match self.what_is_wrong(paths, &env) {
                Ok(why) => refuted(self.spec, &self.call, &env, why),
                Err(unsupported) => Verdict::Rejected(unsupported),
            },
            Err(e) => Verdict::Rejected(e),
        }
    }

    /// Says what goes wrong on an input. Fails if it reaches something unsupported.
    fn what_is_wrong(&self, paths: &[Path], env: &Env) -> Result<String, String> {
        let taken = paths.iter().find(|p| p.cond.eval(env) == Some(1)).expect("each input takes a path");
        match &taken.end {
            End::Unsupported(why) => return Err(why.clone()),
            End::Fault(why) => return Ok(why.clone()),
            End::Cut(at) => return Err(format!("the loop at {} is not supported here", self.describe(*at))),
            End::Return { .. } => {}
        }
        if self.behaves(taken).eval(env) == Some(0) {
            return Ok("breaks the calling convention".into());
        }
        if self.spec.property.is_some() {
            let nothing = || "Z3's counterexample shows nothing wrong, or Rustle can't tell what".into();
            return property::explain(self, taken, env).ok_or_else(nothing);
        }
        if self.spec.ret != 0 {
            let (got, want) = (self.result(&taken.state), (self.spec.result)(&self.call));
            if got.eq(&want).eval(env) == Some(0) {
                return Ok(format!("returns {}, expected {}", show(&got, env), show(&want, env)));
            }
        }
        let mut places = taken.state.lent.written();
        places.push(E::var(SOMEWHERE, 64));
        for at in places {
            let (got, want) = (taken.state.lent.byte(&at), self.spec.memory(&self.call, None, &at));
            if got.eq(&want).eval(env) == Some(0) {
                let place = self.place(at.eval(env).unwrap_or(0), env);
                return Ok(format!("leaves {} at {place}, expected {}", show(&got, env), show(&want, env)));
            }
        }
        Err("Z3's counterexample shows nothing wrong, which is a bug in Rustle".into())
    }

    /// Which element `address` is in.
    fn place(&self, address: u128, env: &Env) -> String {
        for (i, p) in self.call.pointers() {
            let get = |e: &E| e.eval(env).unwrap_or(0);
            let distance = address.wrapping_sub(get(&self.call[i]));
            if distance < get(&self.call.size(i)) {
                let (element, byte) = (distance / p.bytes() as u128, distance % p.bytes() as u128);
                return format!("byte {byte} of element {element} of argument {i}");
            }
        }
        format!("{address:#x}")
    }
}

fn regions(call: &Call) -> Vec<memory::Region> {
    let region = |(i, p): (usize, Param)| memory::Region {
        start: call[i].clone(),
        size: call.size(i),
        writable: p.is_mutable(),
    };
    call.pointers().map(region).collect()
}

/// A caller's state: arguments in their registers and anything at all elsewhere,
/// including the unused upper half of a register that holds a 32-bit argument.
fn entry_state(arch: Arch, call: &Call, prefix: &str) -> State {
    let mut st = State::unknown(arch, prefix);
    let mut free = arch.arg_regs().iter();
    let mut pass = |value: &E| {
        let r = *free.next().expect("the arguments fit in registers");
        let w = value.width();
        st.regs[r] = if w == 64 { value.clone() } else { st.regs[r].bits(w, 64 - w).concat(value) };
    };
    for (i, p) in call.params() {
        pass(&call[i]);
        if let Param::Slice { .. } = p {
            pass(&call.len(i));
        }
    }
    st.lent.regions = Rc::new(regions(call));
    st
}

fn refuted(spec: &Spec, call: &Call, env: &Env, why: String) -> Verdict {
    // What the property doesn't mention can have any value.
    let args = call.params().map(|(i, _)| env.get(&value_name(i)).copied().unwrap_or(0)).collect();
    Verdict::Refuted { args, call: spec.show_call(env), why }
}

/// Values that Z3 left out don't matter, so zero stands for them.
fn show(e: &E, env: &Env) -> String {
    e.eval(env).map_or("a value that depends on garbage".into(), |v| format!("{v:#x}"))
}

/// Does this code compute `spec` for every input, touch only its own stack frame and what
/// it was lent, and follow the calling convention?
pub fn meets_spec(arch: Arch, code: &Code, spec: &'static Spec) -> Verdict {
    let search = |lengths| search(&Problem::new(arch, code, spec, "a"), lengths);
    // The proof of a sort can take hours, also where 2 elements show that it's wrong. With 4,
    // there are so many orders that looking takes a minute, so that waits (decision d-dd2533b2).
    let sorts = spec.property.as_ref().is_some_and(|property| property.permutes);
    if sorts && let Some(wrong) = search(0..=3) {
        return wrong;
    }
    let verdict = prove(arch, code, spec);
    match verdict {
        // There may be no proof because it's wrong.
        Verdict::Rejected(_) => search(if sorts { 4..=4 } else { 0..=23 }).unwrap_or(verdict),
        _ => verdict,
    }
}

/// Like `meets_spec`, but where a proof about a loop fails, this doesn't look for the reason.
pub fn prove(arch: Arch, code: &Code, spec: &'static Spec) -> Verdict {
    let p = Problem::new(arch, code, spec, "a");
    match p.run((0, p.entry.clone()), Loops::Cut(&BTreeSet::new())) {
        // Z3 only knows the fold as some function, so what it finds wrong may not be.
        Ok(paths) if spec.fold.is_some() || spec.property.is_some() => match p.decide(&paths) {
            Verdict::Refuted { .. } => Verdict::Rejected("it has no loop, and the spec has one".into()),
            verdict => verdict,
        },
        Ok(paths) => p.decide(&paths),
        Err(Halt::TooLong | Halt::Garbage) => Verdict::Rejected("it has too many paths".into()),
        Err(Halt::Loop(at)) => match loops::prove(&p, at) {
            Ok(()) => Verdict::Proven,
            Err(why) => Verdict::Rejected(why),
        },
    }
}

/// The function and all that it calls, as far as trying to prove it gets there.
pub fn functions(arch: Arch, code: &Code, spec: &'static Spec) -> Vec<Arc<Code>> {
    let p = Problem::new(arch, code, spec, "a");
    if let Err(Halt::Loop(at)) = p.run((0, p.entry.clone()), Loops::Cut(&BTreeSet::new())) {
        let _ = loops::prove(&p, at);
    }
    p.instances.borrow().functions()
}

/// Looks for an input that a function with loops gets wrong, by going around them for some
/// short lengths, those that are in `lengths`. `None` proves nothing.
fn search(p: &Problem, lengths: RangeInclusive<u128>) -> Option<Verdict> {
    let straight = p.run((0, p.entry.clone()), Loops::Cut(&BTreeSet::new()));
    if straight.is_ok() && p.spec.fold.is_none() && p.spec.property.is_none() {
        return None;
    }
    // The later ones reach the main part of a loop that does 4, 8 or 16 elements at a time, and
    // the last one also those that do 4 at a time and one at a time after that.
    // Sorting can take as many paths as there are orders, so that has to be short.
    let sorts = p.spec.property.as_ref().is_some_and(|property| property.permutes);
    for n in if sorts { &[0, 1, 2, 3, 4][..] } else { &[0, 1, 2, 3, 5, 9, 17, 23] } {
        let n = *n;
        if !lengths.contains(&n) {
            continue;
        }
        let slices = p.call.params().filter(|(_, p)| matches!(p, Param::Slice { .. }));
        let lens: Env = slices.map(|(i, _)| (len_name(i), n)).collect();
        let short = p.assign(&Rc::new(lens.clone()));
        let Ok(paths) = short.run((0, short.entry.clone()), Loops::Follow) else { continue };
        if let Ok(Answer::Refuted(mut env)) = short.all_right(&paths, 10) {
            env.extend(lens);
            if let Ok(why) = short.what_is_wrong(&paths, &env) {
                return Some(refuted(p.spec, &p.call, &env, why));
            }
        }
    }
    None
}

/// All paths of a function as one.
struct Summary {
    result: E,
    behaves: E,
    /// What is in lent memory somewhere.
    byte: E,
    paths: Vec<Path>,
}

fn summarize(p: &Problem) -> Result<Summary, String> {
    let paths = p.run((0, p.entry.clone()), Loops::Cut(&BTreeSet::new())).map_err(|halt| match halt {
        Halt::Loop(at) => format!("the loop at {} is not supported here", p.describe(at)),
        Halt::TooLong | Halt::Garbage => "it has too many paths".into(),
    })?;
    // Exactly one path's condition holds, so the last needs no test.
    let merge = |value: &dyn Fn(&Path) -> E| {
        let (last, rest) = paths.split_last().expect("there is a path");
        rest.iter().fold(value(last), |other, path| path.cond.ite(&value(path), &other))
    };
    Ok(Summary {
        result: merge(&|path| p.result(&path.state)),
        behaves: merge(&|path| p.behaves(path)),
        byte: merge(&|path| path.state.lent.byte(&E::var(SOMEWHERE, 64))),
        paths,
    })
}

/// Do two binaries both behave, return the same value and leave the same in memory, for
/// every input? This doesn't use the spec's result. `None` if one of them has a loop, which
/// takes the spec to say anything about.
pub fn agree(a: (Arch, &Code), b: (Arch, &Code), spec: &'static Spec) -> Option<Verdict> {
    let (a, b) = (Problem::new(a.0, a.1, spec, "a"), Problem::new(b.0, b.1, spec, "b"));
    if spec.fold.is_some() || spec.property.is_some() || [&a, &b].iter().any(|p| has_loop(p)) {
        return None;
    }
    let (sa, sb) = match (summarize(&a), summarize(&b)) {
        (Ok(sa), Ok(sb)) => (sa, sb),
        (Err(e), _) | (_, Err(e)) => return Some(Verdict::Rejected(e)),
    };
    let mut same = sa.behaves.and(&sb.behaves);
    if spec.ret != 0 {
        same = same.and(&sa.result.eq(&sb.result));
    }
    if a.writes_memory() {
        same = same.and(&sa.byte.eq(&sb.byte));
    }
    let env = match solver::prove(&a.guarantees(&sa.paths).and(&b.guarantees(&sb.paths)).implies(&same), SECONDS) {
        Ok(Answer::Proven) => return Some(Verdict::Proven),
        Ok(Answer::Refuted(env)) => env,
        Err(e) => return Some(Verdict::Rejected(e)),
    };
    for (which, p, s) in [("first", &a, &sa), ("second", &b, &sb)] {
        if s.behaves.eval(&env) == Some(0) {
            return Some(match p.what_is_wrong(&s.paths, &env) {
                Ok(why) => refuted(spec, &a.call, &env, format!("the {which} {why}")),
                Err(unsupported) => Verdict::Rejected(unsupported),
            });
        }
    }
    let why = if spec.ret != 0 && sa.result.eq(&sb.result).eval(&env) == Some(0) {
        format!("the first returns {}, the second {}", show(&sa.result, &env), show(&sb.result, &env))
    } else {
        let place = a.place(env.get(SOMEWHERE).copied().unwrap_or(0), &env);
        format!("the first leaves {} at {place}, the second {}", show(&sa.byte, &env), show(&sb.byte, &env))
    };
    Some(refuted(spec, &a.call, &env, why))
}

fn has_loop(p: &Problem) -> bool {
    matches!(p.run((0, p.entry.clone()), Loops::Cut(&BTreeSet::new())), Err(Halt::Loop(_)))
}
