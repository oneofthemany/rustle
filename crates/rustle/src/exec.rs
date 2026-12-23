//! Symbolic execution of one function, along every path, also through the functions that
//! it calls.

use crate::arch::{self, Arch, Next, State, Stop};
use crate::code::{Code, Place};
use crate::expr::E;
use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap};
use std::sync::Arc;

/// Bounds the work, also on loops that are followed around.
const MAX_STEPS: usize = 40_000;
/// The same on known inputs, which are short.
const MAX_KNOWN_STEPS: usize = 40_000;

/// How a path ends.
#[derive(Clone, Debug)]
pub enum End {
    /// Goes back to its caller, if `valid`: with the return address and stack as at entry.
    Return { valid: E },
    /// Does something that it must not.
    Fault(String),
    /// Reaches something that Rustle can't follow. That is fine only if no input gets here.
    Unsupported(String),
    /// Arrives at one of the places where paths are cut.
    Cut(u64),
}

/// One way through the function.
pub struct Path {
    /// Holds for the inputs that take this path. Exactly one path's condition holds for each input.
    pub cond: E,
    pub state: State,
    pub end: End,
}

pub enum Loops<'a> {
    /// End paths at these places, and fail at any other that one path reaches twice.
    Cut(&'a BTreeSet<u64>),
    /// Go around until the loop ends.
    Follow,
    /// The same on known inputs, showing the state before each instruction. Fails if what it
    /// does depends on garbage.
    Known(&'a mut dyn FnMut(u64, &State)),
}

#[derive(Debug)]
pub enum Halt {
    /// A path got back to this place.
    Loop(u64),
    TooLong,
    Garbage,
}

/// The functions that a run is in, each with how it got there. A function that is called from
/// two places is there twice, so an offset with its number says which call it is about.
#[derive(Default)]
pub struct Instances {
    /// Whether a call of the function under test to itself stands for what its spec says,
    /// instead of being followed. Not in runs on known inputs, which follow it.
    pub contract: bool,
    all: Vec<Instance>,
    known: HashMap<(u64, Place), usize>,
}

struct Instance {
    code: Arc<Code>,
    /// Where it returns to, and the address of that. `None` is the caller of the function
    /// under test.
    back: Option<(u64, E)>,
    depth: usize,
}

/// How deep calls can be nested, which also stops recursion.
const MAX_DEPTH: usize = 24;
/// Offsets have these bits, and the number of the instance is above them.
const OFFSET: u64 = u32::MAX as u64;

impl Instances {
    pub fn new(code: &Code) -> Instances {
        let root = Instance { code: Arc::new(code.clone()), back: None, depth: 0 };
        Instances { contract: false, all: vec![root], known: HashMap::new() }
    }

    /// Whether `to` is the start of the function under test, called from its own code. Then
    /// the call stands for what the spec says, if `contract`.
    fn is_itself(&self, st: &State, pc: u64, to: &E) -> bool {
        let root = &self.all[0].code;
        let found = st.place_at(to).zip(st.program.as_ref()).and_then(|(place, program)| program.function_at(&place));
        self.contract && st.sample.is_none() && pc >> 32 == 0 && found.is_some_and(|f| f.name == root.name && f.address == root.address)
    }

    /// Every function that was run, first the one under test.
    pub fn functions(&self) -> Vec<Arc<Code>> {
        let mut all: Vec<Arc<Code>> = vec![];
        for instance in &self.all {
            let code = &instance.code;
            if !all.iter().any(|c| c.name == code.name && c.address == code.address) {
                all.push(code.clone());
            }
        }
        all
    }

    /// Says where `pc` is.
    pub fn describe(&self, pc: u64) -> String {
        match (pc >> 32) as usize {
            0 => format!("{pc:#x}"),
            n => format!("{:#x} in {}", pc & OFFSET, self.all[n].code.name),
        }
    }

    /// Calls the function at the address `to`, from the instruction at `pc`. Gives where that
    /// starts, or why it can't be followed.
    fn call(&mut self, arch: Arch, st: &mut State, pc: u64, to: &E, after: Option<u64>) -> Result<u64, Stop> {
        let program = st.program.clone();
        let (place, program) = st.place_at(to).zip(program).ok_or_else(|| arch::call(None))?;
        let name = program.name_at(&place);
        if name.as_deref().is_some_and(arch::is_panic) {
            return Err(arch::call(name.as_deref()));
        }
        let code = program.function_at(&place).ok_or_else(|| arch::call(name.as_deref()))?;
        let caller = &self.all[(pc >> 32) as usize];
        let depth = caller.depth + 1;
        if depth > MAX_DEPTH {
            return Err(Stop::Unsupported(format!("calls are nested more than {MAX_DEPTH} deep, or recursive")));
        }
        let back = match after {
            Some(after) => {
                let address = st.return_address(pc);
                arch.enter_call(st, &address)?;
                Some((pc & !OFFSET | after, address))
            }
            None => caller.back.clone(),
        };
        let next = self.all.len();
        let n = *self.known.entry((pc, place)).or_insert(next);
        if n == next {
            self.all.push(Instance { code, back, depth });
        }
        Ok((n as u64) << 32)
    }
}

struct Work {
    pc: u64,
    cond: E,
    state: State,
    visited: BTreeSet<u64>,
}

/// Follows every path from `pc` and `state` to its end. `entry` is the state in which the
/// function was called.
pub fn run(
    arch: Arch,
    instances: &RefCell<Instances>,
    entry: &State,
    (pc, state): (u64, State),
    mut loops: Loops,
) -> Result<Vec<Path>, Halt> {
    let mut paths = vec![];
    let mut work = vec![Work { pc, cond: E::bool(true), state, visited: BTreeSet::new() }];
    let mut steps = 0;
    let most = if let Loops::Known(_) = loops { MAX_KNOWN_STEPS } else { MAX_STEPS };
    while let Some(Work { pc, mut cond, mut state, mut visited }) = work.pop() {
        steps += 1;
        if steps > most {
            return Err(Halt::TooLong);
        }
        match &mut loops {
            Loops::Cut(cuts) => {
                // Only the place where this run started has nothing visited yet.
                if cuts.contains(&pc) && !visited.is_empty() {
                    paths.push(Path { cond, state, end: End::Cut(pc) });
                    continue;
                }
                if !visited.insert(pc) {
                    return Err(Halt::Loop(pc));
                }
            }
            Loops::Follow => {}
            Loops::Known(observe) => {
                if cond.as_const().is_none() {
                    return Err(Halt::Garbage);
                }
                observe(pc, &state);
            }
        }

        let mut instances = instances.borrow_mut();
        let base = pc & !OFFSET;
        let this = &instances.all[(pc >> 32) as usize];
        let (code, back) = (this.code.clone(), this.back.clone());
        state.nested = back.is_some();
        let next = arch.step(&code, pc & OFFSET, entry, &mut state);
        // What the instruction needs comes first: without it, nothing after it can be trusted.
        for (ok, why) in std::mem::take(&mut state.needs) {
            // On known inputs, an address on the stack is known too (decision d-842552b4).
            let ok = state.sample.as_ref().map_or(ok.clone(), |env| ok.assign(env));
            if ok.as_const() != Some(1) {
                let end = End::Fault(format!("{why}, at {}", instances.describe(pc)));
                paths.push(Path { cond: cond.and(&ok.not()), state: state.clone(), end });
                cond = cond.and(&ok);
            }
        }
        if cond.as_const() == Some(0) {
            continue;
        }
        // An offset outside of the function, which may be before it, leads to no instruction.
        let within = |to: u64| base | if code.contains(to) { to } else { OFFSET };
        // Whether an input gets to where it stops is for the solver to say.
        let next = next.and_then(|next| match next {
            Next::Call { to, after } if instances.is_itself(&state, pc, &to) => match after {
                Some(after) => state.call_itself(pc).map(|()| Next::Goto(base | after)),
                None => Err(Stop::Unsupported("it jumps to its own start".into())),
            },
            Next::Call { to, after } => instances.call(arch, &mut state, pc, &to, after).map(Next::Goto),
            Next::Back { to } => match &back {
                Some((pc, address)) if to.same(address) => Ok(Next::Goto(*pc)),
                _ => Err(Stop::Unsupported("it does not return to where it was called".into())),
            },
            Next::Goto(to) => Ok(Next::Goto(within(to))),
            Next::Branch { cond, taken, otherwise } => {
                Ok(Next::Branch { cond, taken: within(taken), otherwise: within(otherwise) })
            }
            Next::Return { .. } => Ok(next),
        });
        let within = |why: String| if base == 0 { why } else { format!("{why}, in {}", code.name) };
        let next = next.and_then(|next| match state.settle() {
            Ok(()) => Ok(next),
            Err(stop) => Err(stop.at("instruction".into(), pc & OFFSET)),
        });
        // In a run on known inputs, only addresses on the stack are left to fill in.
        let next = next.map(|next| match (next, &state.sample) {
            (Next::Branch { cond, taken, otherwise }, Some(env)) => {
                Next::Branch { cond: cond.assign(env), taken, otherwise }
            }
            (next, _) => next,
        });
        let mut go = |pc, cond, state| work.push(Work { pc, cond, state, visited: visited.clone() });
        match next {
            Err(Stop::Fault(why)) => paths.push(Path { cond, state, end: End::Fault(within(why)) }),
            Err(Stop::Unsupported(why)) => paths.push(Path { cond, state, end: End::Unsupported(within(why)) }),
            Ok(Next::Return { valid }) => paths.push(Path { cond, state, end: End::Return { valid } }),
            Ok(Next::Goto(to)) => go(to, cond, state),
            Ok(Next::Call { .. } | Next::Back { .. }) => unreachable!("these became `Goto`"),
            Ok(Next::Branch { cond: c, taken, otherwise }) => match c.as_const() {
                Some(1) => go(taken, cond, state),
                Some(_) => go(otherwise, cond, state),
                None => {
                    go(taken, cond.and(&c), state.clone());
                    go(otherwise, cond.and(&c.not()), state);
                }
            },
        }
    }
    // An input that a need rules out for certain takes no path.
    paths.retain(|p| p.cond.as_const() != Some(0));
    Ok(paths)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// How a run on known inputs of x86-64 `bytes` ends.
    fn end_of_sample(bytes: &[u8]) -> Result<End, Halt> {
        let instances = RefCell::new(Instances::new(&Code::from(bytes.to_vec())));
        let mut entry = State::unknown(Arch::X86_64, "a");
        entry.sample = Some(std::rc::Rc::new(entry.with_some_stack(&Default::default())));
        let mut observe = |_: u64, _: &State| {};
        let mut paths = run(Arch::X86_64, &instances, &entry, (0, entry.clone()), Loops::Known(&mut observe))?;
        assert_eq!(paths.len(), 1);
        Ok(paths.remove(0).end)
    }

    #[test]
    fn a_sample_knows_how_its_stack_is_aligned() {
        // movaps [rsp-0x18], xmm0; ret. At entry, rsp is 8 above a multiple of 16.
        let aligned = end_of_sample(&[0x0f, 0x29, 0x44, 0x24, 0xe8, 0xc3]);
        assert!(matches!(aligned, Ok(End::Return { .. })), "{aligned:?}");
        // movaps [rsp-0x10], xmm0; ret
        let misaligned = end_of_sample(&[0x0f, 0x29, 0x44, 0x24, 0xf0, 0xc3]);
        assert!(matches!(&misaligned, Ok(End::Fault(why)) if why.contains("not aligned")), "{misaligned:?}");
    }
}
