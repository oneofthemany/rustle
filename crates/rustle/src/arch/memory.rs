//! The memory that a function may use: its own stack frame, and what its caller lends it
//! through references and slices.
//!
//! An address on the stack has to be a known distance from the stack pointer at entry. A
//! function may not touch its caller's frame, nor memory that a signal handler could
//! overwrite. Any other address has to be inside of something that was lent.

use super::{Arch, State, Stop};
use crate::expr::{Bin, E, Env};
use crate::objfile::Constant;
use std::collections::BTreeMap;
use std::rc::Rc;

/// Bytes by their distance from the stack pointer at entry. Each is a byte of a stored
/// value, so that loading a whole value gives back the same expression.
///
/// How deep they may go is limited, because a larger frame could step over the guard page
/// that catches a stack overflow. `rustc` probes such frames, which isn't checked here.
pub type Cells = BTreeMap<i64, (E, u32)>;

pub const MAX_FRAME: i64 = 4096;

/// Lent memory, which holds the function `mem` of the address when the program starts.
#[derive(Clone, Default)]
pub struct Lent {
    pub regions: Rc<Vec<Region>>,
    /// What each address held at first, if not `mem`. It is used where a loop starts again.
    pub start: Option<Rc<dyn Fn(&E) -> E>>,
    /// Addresses and values, oldest first.
    writes: Vec<(E, E)>,
    /// Parts that a call gave new contents, each after as many of `writes` as it says.
    replaced: Vec<(usize, Replaced)>,
    /// Addresses that were read, in any order.
    pub reads: Vec<(E, u32)>,
}

/// `count` elements of 32 bits from `start`, which a call replaced with new ones. What the new
/// ones are is only what the proof that uses them says.
#[derive(Clone, Debug)]
pub struct Replaced {
    pub start: E,
    pub count: E,
    /// The name of the new elements, as a function of their index from `start`.
    pub name: String,
}

impl Replaced {
    /// The new element at `index` from the start.
    pub fn element(&self, index: &E) -> E {
        E::app(&self.name, index, 32)
    }
    /// Whether `address` is in it, and if so, the byte there.
    fn byte(&self, address: &E) -> (E, E) {
        let distance = address.sub(&self.start);
        let inside = distance.ult(&self.count.shift(Bin::Shl, 2));
        let element = self.element(&distance.shift(Bin::Lshr, 2));
        let which = distance.low(2);
        let byte = (1..4).fold(element.bits(0, 8), |other, i| {
            which.eq(&E::konst(i as u128, 2)).ite(&element.bits(i * 8, 8), &other)
        });
        (inside, byte)
    }
}

/// A call of the function under test to itself, which isn't followed. What it may assume and
/// what it does are for the proof to say.
#[derive(Clone, Debug)]
pub struct Recursion {
    /// The part of the slice that it is given, which it gave new contents.
    pub part: Replaced,
    /// The stack pointer at the call, before any return address is pushed.
    pub sp: E,
    /// What it returns.
    pub result: E,
}

/// A change to lent memory, in the order of a path.
pub enum Step<'a> {
    Write(&'a E, &'a E),
    Replace(&'a Replaced),
}

/// `size` bytes at `start`, which don't wrap around.
#[derive(Debug)]
pub struct Region {
    pub start: E,
    pub size: E,
    pub writable: bool,
}

impl std::fmt::Debug for Lent {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.debug_struct("Lent").field("regions", &self.regions).field("writes", &self.writes).field("replaced", &self.replaced).finish()
    }
}

/// The byte at `address` when the program starts.
pub fn original_byte(address: &E) -> E {
    E::app("mem", address, 8)
}

/// Joins bytes, lowest first.
pub fn join(bytes: impl IntoIterator<Item = E>) -> E {
    bytes.into_iter().reduce(|low, high| high.concat(&low)).expect("at least one byte")
}

impl Lent {
    /// Addresses and values, oldest first. Parts that calls replaced are not among them.
    pub fn writes(&self) -> &[(E, E)] {
        &self.writes
    }

    /// Whether a call replaced some part.
    pub fn has_replaced(&self) -> bool {
        !self.replaced.is_empty()
    }

    /// Every change, oldest first.
    pub fn steps(&self) -> Vec<Step<'_>> {
        let mut all = vec![];
        let mut parts = self.replaced.iter().peekable();
        for (i, (at, value)) in self.writes.iter().enumerate() {
            while let Some((_, part)) = parts.next_if(|(after, _)| *after <= i) {
                all.push(Step::Replace(part));
            }
            all.push(Step::Write(at, value));
        }
        all.extend(parts.map(|(_, part)| Step::Replace(part)));
        all
    }

    /// Gives `part` new contents, after the writes so far.
    pub fn replace(&mut self, part: Replaced) {
        self.replaced.push((self.writes.len(), part));
    }

    /// The byte that was at `address` before any write.
    pub fn first(&self, address: &E) -> E {
        self.start.as_ref().map_or_else(|| original_byte(address), |start| start(address))
    }

    /// The byte that is at `address` now.
    pub fn byte(&self, address: &E) -> E {
        self.steps().into_iter().fold(self.first(address), |before, step| {
            let (at, value) = match step {
                Step::Write(at, value) => (at, value),
                Step::Replace(part) => {
                    let (inside, byte) = part.byte(address);
                    return inside.ite(&byte, &before);
                }
            };
            let (distance, size) = (address.sub(at), value.width() / 8);
            match distance.as_const() {
                Some(d) if d < size as u128 => value.bits(d as u32 * 8, 8),
                Some(_) => before,
                None => (0..size).fold(before, |other, i| {
                    distance.eq(&E::konst(i as u128, 64)).ite(&value.bits(i * 8, 8), &other)
                }),
            }
        })
    }

    /// Whether no write reached `address`.
    pub fn is_untouched(&self, address: &E) -> E {
        let written = self.writes.iter().fold(E::bool(true), |all, (at, value)| {
            let size = E::konst(value.width() as u128 / 8, 64);
            all.and(&address.sub(at).ult(&size).not())
        });
        self.replaced.iter().fold(written, |all, (_, part)| all.and(&part.byte(address).0.not()))
    }

    /// Whether a variable whose name satisfies `test` is in an address or value that was
    /// written or read.
    pub fn mentions(&self, test: &dyn Fn(&str) -> bool) -> bool {
        self.writes.iter().any(|(at, value)| at.mentions(test) || value.mentions(test))
            || self.replaced.iter().any(|(_, part)| part.start.mentions(test) || part.count.mentions(test))
            || self.reads.iter().any(|(at, _)| at.mentions(test))
    }

    /// The address of every byte that was written.
    pub fn written(&self) -> Vec<E> {
        let bytes = |(at, value): &(E, E)| {
            let at = at.clone();
            (0..value.width() / 8).map(move |i| at.add(&E::konst(i as u128, 64)))
        };
        self.writes.iter().flat_map(bytes).collect()
    }
}

impl State {
    /// Whether `address` has to do with the stack. If not, it can only be in lent memory.
    /// Fails if there is no telling.
    fn is_on_stack(&self, address: &E) -> Result<bool, Stop> {
        if self.stack_offset(address).is_some() {
            return Ok(true);
        }
        if address.mentions(|name| name == self.stack_base) {
            return Err(Stop::Unsupported("the address is not a known place on the stack".into()));
        }
        if address.mentions(|name| name.contains("_global_") || name.contains("_return_")) {
            return Err(Stop::Unsupported("it uses global data".into()));
        }
        if self.lent.regions.is_empty() {
            return Err(Stop::Unsupported("the address is neither on the stack nor lent".into()));
        }
        Ok(false)
    }

    /// Requires `size` bytes at `address` to be inside of one lent region.
    fn need_lent(&mut self, address: &E, size: u32, write: bool) {
        let size = E::konst(size as u128, 64);
        let inside = |r: &Region| {
            let last = r.size.sub(&size);
            r.size.ult(&size).not().and(&last.ult(&address.sub(&r.start)).not())
        };
        let regions = self.lent.regions.iter().filter(|r| r.writable || !write);
        let ok = regions.fold(E::bool(false), |ok, r| ok.or(&inside(r)));
        let verb = if write { "writes" } else { "reads" };
        self.needs.push((ok, format!("{verb} memory that it was not given")));
    }

    /// How far `address` is from the stack pointer at entry, if that is known.
    fn stack_offset(&self, address: &E) -> Option<i64> {
        address.as_var_plus(&self.stack_base)
    }

    /// Checks an access to `size` bytes, and gives their offset.
    fn check(&self, address: &E, size: u32, verb: &str) -> Result<i64, Stop> {
        let unknown = || Stop::Unsupported("the address is not a known place on the stack".into());
        let at = self.stack_offset(address).ok_or_else(unknown)?;
        let sp = self.stack_offset(&self.regs[self.arch.stack_reg()]).ok_or_else(unknown)?;
        if at < -MAX_FRAME {
            return Err(Stop::Unsupported(format!("the stack frame is over {MAX_FRAME} bytes")));
        }
        if at > -(size as i64) {
            return Err(Stop::Fault(format!("{verb} its caller's stack frame, at entry sp{at:+}")));
        }
        if at < sp - self.arch.red_zone() {
            return Err(Stop::Fault(format!("{verb} unprotected memory below the stack pointer")));
        }
        Ok(at)
    }

    /// The value of a constant in the program.
    fn load_constant(&self, address: &E, size: u32) -> Option<E> {
        let place = self.place_at(address)?;
        Some(match self.program.as_ref()?.constant(&place, size as usize)? {
            Constant::Bytes(bytes) => join(bytes.iter().map(|b| E::konst(*b as u128, 8))),
            Constant::Address(place) => self.address_of(&place),
        })
    }

    pub(super) fn load(&mut self, address: &E, size: u32) -> Result<E, Stop> {
        if let Some(constant) = self.load_constant(address, size) {
            return Ok(constant);
        }
        if !self.is_on_stack(address)? {
            self.need_lent(address, size, false);
            let bytes = (0..size).map(|i| self.lent.byte(&address.add(&E::konst(i as u128, 64))));
            let value = join(bytes);
            if let Some(env) = &self.sample {
                return Ok(value.assign(env));
            }
            if !self.lent.reads.iter().any(|(at, n)| *n >= size && at.same(address)) {
                self.lent.reads.push((address.clone(), size));
            }
            return Ok(value);
        }
        let at = self.check(address, size, "reads")?;
        for offset in at..at + size as i64 {
            if !self.stack.contains_key(&offset) {
                // Never written, so it holds anything, but the same thing if read again.
                let garbage = self.undefined(8);
                self.stack.insert(offset, (garbage, 0));
            }
        }
        Ok(self.peek(at, size).expect("every byte has a value now"))
    }

    pub(super) fn store(&mut self, address: &E, value: &E) -> Result<(), Stop> {
        if !self.is_on_stack(address)? {
            self.need_lent(address, value.width() / 8, true);
            if self.sample.is_some() {
                // Only the last one at an address matters. This keeps long runs fast.
                self.lent.writes.retain(|(at, old)| old.width() != value.width() || !at.same(address));
            }
            self.lent.writes.push((address.clone(), value.clone()));
            return Ok(());
        }
        let at = self.check(address, value.width() / 8, "writes")?;
        self.poke(at, value);
        Ok(())
    }

    /// The `size` bytes at `offset` from the stack pointer at entry, if all are known.
    pub fn peek(&self, offset: i64, size: u32) -> Option<E> {
        let bytes: Vec<&(E, u32)> =
            (0..size).map(|i| self.stack.get(&(offset + i as i64))).collect::<Option<_>>()?;
        let (value, first) = bytes[0];
        let whole = (first + size) * 8 <= value.width()
            && bytes.iter().zip(*first..).all(|((v, byte), want)| v.is_same(value) && *byte == want);
        if whole {
            return Some(value.bits(first * 8, size * 8));
        }
        Some(join(bytes.iter().map(|(v, byte)| v.bits(byte * 8, 8))))
    }

    /// Where whole values are on the stack, and their sizes in bytes.
    pub fn stack_values(&self) -> Vec<(i64, u32)> {
        let whole = |(&at, (value, byte)): (&i64, &(E, u32))| {
            let size = value.width() / 8;
            let is_rest = |i: u32| {
                self.stack.get(&(at + i as i64)).is_some_and(|(v, b)| v.is_same(value) && *b == i)
            };
            (*byte == 0 && (0..size).all(is_rest)).then_some((at, size))
        };
        self.stack.iter().filter_map(whole).collect()
    }

    /// Puts `value` at `offset` from the stack pointer at entry, without any check.
    pub fn poke(&mut self, offset: i64, value: &E) {
        if value.width() == 128 {
            // It is often two values of 64 bits, which change separately.
            self.poke(offset, &value.bits(0, 64));
            return self.poke(offset + 8, &value.bits(64, 64));
        }
        for byte in 0..value.width() / 8 {
            self.stack.insert(offset + byte as i64, (value.clone(), byte));
        }
    }

    /// What a call that keeps the calling convention leaves, without its return: the registers
    /// that it may change hold anything, as do the flags and the stack below the stack pointer.
    /// It may change the high halves of the vector registers whose low halves it keeps.
    pub fn after_call(&mut self) -> Result<(), Stop> {
        let arch = self.arch;
        for r in 0..self.regs.len() {
            if !arch.callee_saved().contains(&r) {
                self.regs[r] = self.undefined(64);
            }
        }
        for f in 0..self.flags.len() {
            self.flags[f] = self.undefined(1);
        }
        for v in 0..self.vectors.len() {
            let fresh = self.undefined(128);
            let kept = arch.callee_saved_vectors().contains(&v);
            self.vectors[v] = if kept { fresh.bits(64, 64).concat(&self.vectors[v].low(64)) } else { fresh };
        }
        let sp = self.stack_offset(&self.regs[arch.stack_reg()]).ok_or_else(|| {
            Stop::Unsupported("the stack pointer is no longer a known distance from entry".into())
        })?;
        self.stack = self.stack.split_off(&sp);
        Ok(())
    }

    /// Calls the function under test from the instruction at `pc`, with a slice as its first
    /// argument, without following the call. The slice holds anything new afterwards, and
    /// the state is what any call leaves.
    pub fn call_itself(&mut self, pc: u64) -> Result<(), Stop> {
        let args = self.arch.arg_regs();
        let (start, count) = (self.regs[args[0]].clone(), self.regs[args[1]].clone());
        let sp = self.regs[self.arch.stack_reg()].clone();
        let part = Replaced { start, count, name: self.fresh_name(&format!("sorted{:x}", pc & u32::MAX as u64)) };
        self.lent.replace(part.clone());
        self.after_call()?;
        let result = self.regs[self.arch.return_reg()].clone();
        self.recursions.push(Recursion { part, sp, result });
        Ok(())
    }

    /// Forgets what an instruction left without protection. This has to follow every
    /// instruction: a signal may arrive before the next one and overwrite it.
    pub fn settle(&mut self) -> Result<(), Stop> {
        let sp = self.stack_offset(&self.regs[self.arch.stack_reg()]).ok_or_else(|| {
            Stop::Unsupported("the stack pointer is no longer a known distance from entry".into())
        })?;
        if sp < -MAX_FRAME {
            return Err(Stop::Unsupported(format!("the stack frame is over {MAX_FRAME} bytes")));
        }
        self.stack = self.stack.split_off(&(sp - self.arch.red_zone()));
        Ok(())
    }
}

impl State {
    /// What is certain about the stack pointer at entry, and about `size` bytes at `start`
    /// that the caller lends: there is room for the frame, and they aren't in it.
    ///
    /// A function that calls itself needs more room, which grows with the length of its
    /// slice of 32-bit elements, its only one, if `calls_itself`.
    pub fn frame_is_free(&self, lent: &[Region], calls_itself: bool) -> E {
        let sp = E::var(&self.stack_base, 64);
        let below = match lent {
            [one] if calls_itself => room_for_calls(&one.size.shift(Bin::Lshr, 2)),
            _ => E::konst(2 * MAX_FRAME as u128, 64),
        };
        stack_is_free(self.arch, &sp, lent, &below)
    }

    /// That the stack pointer at a call of the function under test to itself is where the
    /// callee may assume it to be, given where it was at entry: aligned, and at most
    /// `MAX_FRAME` below. With `room_carries_over`, the rest of what `frame_is_free` says
    /// with `calls_itself` follows for the callee.
    pub fn call_sp_is_right(&self, call: &Recursion) -> E {
        let entry = E::var(&self.stack_base, 64);
        let below = entry.sub(&call.sp);
        let aligned = call.sp.and(&E::konst(15, 64)).is_zero();
        aligned.and(&entry.ult(&call.sp).not()).and(&E::konst(MAX_FRAME as u128, 64).ult(&below).not())
    }
}

/// Where the stack pointer is at the start of the callee, after a call at `sp`. The call
/// pushes the return address on x86-64.
pub fn callee_sp(arch: Arch, sp: &E) -> E {
    sp.sub(&E::konst(if arch == Arch::X86_64 { 8 } else { 0 }, 64))
}

/// Whether the most that a call moves the stack pointer down, `MAX_FRAME` and a return
/// address, is less than one level of `room_for_calls`, which `room_carries_over` relies on.
pub const ROOM_IS_ENOUGH: bool = MAX_FRAME + 8 <= 2 * MAX_FRAME;

/// How many bytes below the stack pointer at entry a function that calls itself, on a slice
/// of `len` elements, needs free: 2 * `MAX_FRAME` for each level, and the levels are at most
/// 1 + the number of bits of `len`, since each call is for less than half of the slice.
pub fn room_for_calls(len: &E) -> E {
    // As a ladder, from the highest bit down, which Z3 decides much faster than a sum.
    let level = |levels: u128| E::konst(levels * 2 * MAX_FRAME as u128, 64);
    (0..64).fold(level(1), |below, bit| len.ult(&E::konst(1 << bit, 64)).not().ite(&level(bit as u128 + 2), &below))
}

/// That `sp` is aligned as at the start of a function, and the `below` bytes under it are
/// free, which also means that none of `lent` is there.
pub fn stack_is_free(arch: Arch, sp: &E, lent: &[Region], below: &E) -> E {
    let not_after = |a: &E, b: &E| b.ult(a).not();
    // Both calling conventions have it at a multiple of 16 before a call.
    let pushed = if arch == Arch::X86_64 { 8 } else { 0 };
    let aligned = sp.and(&E::konst(15, 64)).eq(&E::konst(pushed, 64));
    lent.iter().fold(aligned.and(&not_after(below, sp)), |all, r| {
        let apart = not_after(sp, &r.start).or(&not_after(&r.start.add(&r.size), &sp.sub(below)));
        all.and(&apart.or(&r.size.is_zero()))
    })
}

impl State {
    /// `known`, and somewhere that the stack could be, for a run on known inputs.
    pub fn with_some_stack(&self, known: &Env) -> Env {
        let mut env = known.clone();
        env.insert(self.stack_base.clone(), if self.arch == Arch::X86_64 { (1 << 46) - 8 } else { 1 << 46 });
        env
    }
    /// Whether `e` depends on where the stack is.
    pub fn is_about_stack(&self, e: &E) -> bool {
        e.mentions(|name| name == self.stack_base)
    }
}

impl Arch {
    pub fn stack_reg(self) -> usize {
        match self {
            Arch::Aarch64 => 31,
            Arch::X86_64 => 4,
        }
    }
    /// How many bytes below the stack pointer signal handlers leave alone.
    pub fn red_zone(self) -> i64 {
        match self {
            Arch::Aarch64 => 0,
            Arch::X86_64 => 128,
        }
    }
}
