//! What each architecture supplies: a decoder, semantics and a calling convention.

mod aarch64;
mod aarch64_simd;
pub mod memory;
mod x86_64;
mod x86_64_simd;

use crate::code::{Code, Place};
use crate::objfile::Program;
use crate::expr::{E, Env};
use std::rc::Rc;
use std::sync::Arc;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Arch {
    Aarch64,
    X86_64,
}

/// Registers and flags. Registers are numbered as in instruction encodings, and
/// aarch64's SP is number 31. Flags are `N Z C V` or `CF ZF SF OF PF`.
#[derive(Clone, Debug)]
pub struct State {
    pub regs: Vec<E>,
    pub flags: Vec<E>,
    /// The 128-bit vector registers: V0 to V31, or XMM0 to XMM15.
    pub vectors: Vec<E>,
    stack: memory::Cells,
    /// The memory that the caller lent to the function.
    pub lent: memory::Lent,
    /// What the last instruction needs to be true, or else goes wrong.
    pub needs: Vec<(E, String)>,
    /// In a run on known inputs, the contents of lent memory.
    pub sample: Option<Rc<Env>>,
    /// The file that the code is from.
    pub program: Option<Arc<Program>>,
    /// The address of the instruction's operand, if that is relative to RIP.
    ip_relative: Option<E>,
    /// Whether this is in a function that the one under test called.
    pub nested: bool,
    /// The calls of the function under test to itself that stand for what its spec says.
    pub recursions: Vec<memory::Recursion>,
    /// What the names of addresses start with, which don't change while the program runs.
    names: String,
    /// The variable that is the stack pointer at entry.
    stack_base: String,
    arch: Arch,
    undefined: u32,
    prefix: String,
}

impl State {
    /// A state in which nothing is known. Its variables are `{prefix}_r0`, `{prefix}_f0`, ...
    pub fn unknown(arch: Arch, prefix: &str) -> State {
        let (regs, flags, vectors) = match arch {
            Arch::Aarch64 => (32, 4, 32),
            Arch::X86_64 => (16, 5, 16),
        };
        State {
            regs: (0..regs).map(|i| E::var(format!("{prefix}_r{i}"), 64)).collect(),
            flags: (0..flags).map(|i| E::var(format!("{prefix}_f{i}"), 1)).collect(),
            vectors: (0..vectors).map(|i| E::var(format!("{prefix}_v{i}"), 128)).collect(),
            stack: memory::Cells::new(),
            lent: memory::Lent::default(),
            needs: vec![],
            sample: None,
            program: None,
            ip_relative: None,
            nested: false,
            recursions: vec![],
            names: prefix.to_string(),
            stack_base: format!("{prefix}_r{}", arch.stack_reg()),
            arch,
            undefined: 0,
            prefix: prefix.to_string(),
        }
    }

    /// The same memory, but nothing known about registers and the stack, whose new names
    /// start with `prefix`. The stack pointer at entry is still the same variable.
    pub fn forgotten(&self, prefix: &str) -> State {
        State {
            stack_base: self.stack_base.clone(),
            lent: self.lent.clone(),
            sample: self.sample.clone(),
            program: self.program.clone(),
            names: self.names.clone(),
            ..State::unknown(self.arch, prefix)
        }
    }

    /// The address of `place`, which is the same whenever it is used.
    pub fn address_of(&self, place: &Place) -> E {
        let start = E::var(format!("{}_global_{}", self.names, place.area), 64);
        start.add(&E::konst(place.offset as u128, 64))
    }
    /// The place that has this address.
    pub fn place_at(&self, address: &E) -> Option<Place> {
        let (name, offset) = address.as_any_var_plus()?;
        let area = name.strip_prefix(&self.names)?.strip_prefix("_global_")?;
        Some(Place { area: area.into(), offset })
    }
    /// The address of the instruction after a call, which is the same for each time round a loop.
    pub fn return_address(&self, call: u64) -> E {
        E::var(format!("{}_return_{call:x}", self.names), 64)
    }

    /// The address of something outside the function, which isn't known.
    fn global(&mut self) -> E {
        self.undefined += 1;
        E::var(format!("{}_global_unknown_{}", self.prefix, self.undefined), 64)
    }

    /// A name that no other value of this state has, for something new that could be anything.
    pub fn fresh_name(&mut self, what: &str) -> String {
        self.undefined += 1;
        format!("{}_{what}_{}", self.prefix, self.undefined)
    }

    /// Bits that could be anything. A proof has to hold for every value. Paths may use the
    /// same names after they split, since no input takes both.
    fn undefined(&mut self, width: u32) -> E {
        self.undefined += 1;
        E::var(format!("{}_undefined{width}_{}", self.prefix, self.undefined), width)
    }
}

/// Why an instruction has no result.
#[derive(Debug)]
pub enum Stop {
    /// Rustle can't tell what happens, so nothing can be proved.
    Unsupported(String),
    /// The program does something that it must not, if it gets here.
    Fault(String),
}

impl Stop {
    /// Adds which instruction it was.
    pub fn at(self, what: String, pc: u64) -> Stop {
        match self {
            Stop::Unsupported(why) => Stop::Unsupported(format!("unsupported {what} at {pc:#x}: {why}")),
            Stop::Fault(why) => Stop::Fault(format!("{why} ({what} at {pc:#x})")),
        }
    }
}

/// What a call to `name` means, if its code can't be followed. A panic must not happen.
pub fn call(name: Option<&str>) -> Stop {
    match name {
        Some(name) if is_panic(name) => Stop::Fault(format!("panics, by calling {name}")),
        name => Stop::Unsupported(format!("calls {}", name.unwrap_or("an unknown function"))),
    }
}

/// Whether this is one of the standard library's functions for panics.
pub fn is_panic(name: &str) -> bool {
    name.contains("panicking")
}

fn not_modelled() -> Stop {
    Stop::Unsupported("not modelled".into())
}

/// Where control goes after an instruction. Addresses are offsets into the function.
#[derive(Debug)]
pub enum Next {
    Goto(u64),
    Branch { cond: E, taken: u64, otherwise: u64 },
    /// Returns to the caller if `valid`: the return address and stack are as at entry.
    Return { valid: E },
    /// Returns to this address, from a function that was called by the one under test.
    Back { to: E },
    /// Calls the function at this address. It returns to `after`, or if that is `None`, to
    /// where this function would.
    Call { to: E, after: Option<u64> },
}

impl Arch {
    pub const ALL: [Arch; 2] = [Arch::Aarch64, Arch::X86_64];

    pub fn name(self) -> &'static str {
        match self {
            Arch::Aarch64 => "aarch64",
            Arch::X86_64 => "x86_64",
        }
    }
    pub fn triple(self) -> String {
        format!("{}-unknown-linux-gnu", self.name())
    }

    /// Integer argument registers under AAPCS64 and the System V ABI.
    pub fn arg_regs(self) -> &'static [usize] {
        match self {
            Arch::Aarch64 => &[0, 1, 2, 3, 4, 5, 6, 7],
            Arch::X86_64 => &[7, 6, 2, 1, 8, 9],
        }
    }
    /// X0 and RAX.
    pub fn return_reg(self) -> usize {
        0
    }
    /// Registers that a function has to give back unchanged. X18 is the platform
    /// register, which Linux user code may use freely, so it is not here.
    pub fn callee_saved(self) -> &'static [usize] {
        match self {
            Arch::Aarch64 => &[19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31],
            Arch::X86_64 => &[3, 4, 5, 12, 13, 14, 15],
        }
    }

    /// The low 64 bits of these vector registers have to be given back unchanged too.
    pub fn callee_saved_vectors(self) -> std::ops::Range<usize> {
        match self {
            Arch::Aarch64 => 8..16,
            Arch::X86_64 => 0..0,
        }
    }

    /// What the CALL or BL instruction does, other than to jump.
    pub fn enter_call(self, st: &mut State, back: &E) -> Result<(), Stop> {
        match self {
            Arch::Aarch64 => st.regs[30] = back.clone(),
            Arch::X86_64 => x86_64::push(st, back)?,
        }
        Ok(())
    }

    /// Runs the instruction at `pc`. Fails on anything that is not modelled.
    pub fn step(self, code: &Code, pc: u64, entry: &State, st: &mut State) -> Result<Next, Stop> {
        match self {
            Arch::Aarch64 => aarch64::step(code, pc, entry, st),
            Arch::X86_64 => x86_64::step(code, pc, entry, st),
        }
    }
}

/// The lanes of a vector, lowest first.
pub fn lanes(v: &E, width: u32) -> Vec<E> {
    (0..v.width() / width).map(|i| v.bits(i * width, width)).collect()
}

/// Applies `f` to each pair of lanes.
fn lanewise(a: &E, b: &E, width: u32, f: impl Fn(&E, &E) -> E) -> E {
    memory::join(lanes(a, width).iter().zip(lanes(b, width)).map(|(a, b)| f(a, &b)))
}

/// `a + b + carry`, with the carry out and signed overflow.
fn add_with_carry(a: &E, b: &E, carry: &E) -> (E, E, E) {
    let w = a.width();
    let wide = a.zext(w + 1).add(&b.zext(w + 1)).add(&carry.zext(w + 1));
    // Equal to the low bits of `wide`, but keeps `x + constant` recognizable.
    let r = a.add(b).add(&carry.zext(w));
    let overflow = a.xor(&r).and(&b.xor(&r)).msb();
    (r, wide.bit(w), overflow)
}
