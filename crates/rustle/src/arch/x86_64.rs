//! Semantics for the integer x86-64 instructions, decoded by iced-x86.
//! `crates/x86-oracle` compares them with QEMU's, through Unicorn.

use super::{Next, State, Stop, add_with_carry, call, not_modelled, x86_64_simd};
use crate::code::{Code as Bytes, LinkKind, Place};
use crate::expr::{Bin, E};
use iced_x86::{FlowControl, Code, ConditionCode, Decoder, DecoderOptions, Instruction, Mnemonic, OpKind, Register};

const RAX: usize = 0;
const RDX: usize = 2;
const RSP: usize = 4;
const RBP: usize = 5;
const CF: usize = 0;
const ZF: usize = 1;
const SF: usize = 2;
const OF: usize = 3;
const PF: usize = 4;

/// The number and width of a general-purpose register. AH, BH, CH and DH are not modelled.
fn gpr(r: Register) -> Option<(usize, u32)> {
    let high = matches!(r, Register::AH | Register::BH | Register::CH | Register::DH);
    (r.is_gpr() && !high).then(|| (r.full_register().number(), r.size() as u32 * 8))
}

pub(super) fn read_reg(st: &State, r: Register) -> Option<E> {
    gpr(r).map(|(n, w)| st.regs[n].low(w))
}

fn operand_width(i: &Instruction, op: u32) -> Result<u32, Stop> {
    let width = match i.op_kind(op) {
        OpKind::Register => gpr(i.op_register(op)).map(|(_, w)| w),
        OpKind::Memory => Some(i.memory_size().size() as u32 * 8).filter(|w| matches!(w, 8 | 16 | 32 | 64)),
        _ => None,
    };
    width.ok_or_else(not_modelled)
}

/// The address of a memory operand.
pub(super) fn address(st: &State, i: &Instruction) -> Result<E, Stop> {
    if matches!(i.memory_segment(), Register::FS | Register::GS) {
        return Err(Stop::Unsupported("thread-local storage is not modelled".into()));
    }
    if i.is_ip_rel_memory_operand() {
        return st.ip_relative.clone().ok_or_else(|| Stop::Unsupported("it uses global data".into()));
    }
    effective_address(st, i).ok_or_else(not_modelled)
}

/// Reads operand `op`, giving an immediate the width `w`.
fn read(st: &mut State, i: &Instruction, op: u32, w: u32) -> Result<E, Stop> {
    match i.op_kind(op) {
        OpKind::Register => read_reg(st, i.op_register(op)).ok_or_else(not_modelled),
        OpKind::Memory => {
            let (at, width) = (address(st, i)?, operand_width(i, op)?);
            st.load(&at, width / 8)
        }
        _ => i.try_immediate(op).map(|v| E::konst(v as u128, w)).map_err(|_| not_modelled()),
    }
}

/// Writes operand 0. A 32-bit write to a register clears its upper half, and a narrower
/// one keeps the rest.
fn write(st: &mut State, i: &Instruction, v: &E) -> Result<(), Stop> {
    if i.op0_kind() == OpKind::Memory {
        let at = address(st, i)?;
        return st.store(&at, v);
    }
    let (n, w) = gpr(i.op0_register()).ok_or_else(not_modelled)?;
    assert_eq!(w, v.width());
    st.regs[n] = if w >= 32 {
        v.zext(64)
    } else {
        with_low(&st.regs[n], v)
    };
    Ok(())
}

/// What a register holds once its low bits are `v`. Written like this, and not with a mask, it can
/// be asked about in integers (decision d-1a4d3960).
fn with_low(old: &E, v: &E) -> E {
    let w = v.width();
    old.bits(w, 64 - w).concat(v)
}

pub(super) fn push(st: &mut State, v: &E) -> Result<(), Stop> {
    let at = st.regs[RSP].sub(&E::konst(8, 64));
    st.regs[RSP] = at.clone();
    st.store(&at, v)
}

fn pop(st: &mut State) -> Result<E, Stop> {
    let at = st.regs[RSP].clone();
    let v = st.load(&at, 8)?;
    st.regs[RSP] = at.add(&E::konst(8, 64));
    Ok(v)
}

fn set_result_flags(st: &mut State, r: &E) {
    st.flags[ZF] = r.is_zero();
    st.flags[SF] = r.msb();
    st.flags[PF] = (0..8).fold(E::bool(true), |p, b| p.xor(&r.bit(b)));
}

fn condition(st: &State, cc: ConditionCode) -> Option<E> {
    let f = &st.flags;
    let below_or_equal = f[CF].or(&f[ZF]);
    let less = f[SF].xor(&f[OF]);
    let less_or_equal = less.or(&f[ZF]);
    Some(match cc {
        ConditionCode::o => f[OF].clone(),
        ConditionCode::no => f[OF].not(),
        ConditionCode::b => f[CF].clone(),
        ConditionCode::ae => f[CF].not(),
        ConditionCode::e => f[ZF].clone(),
        ConditionCode::ne => f[ZF].not(),
        ConditionCode::be => below_or_equal,
        ConditionCode::a => below_or_equal.not(),
        ConditionCode::s => f[SF].clone(),
        ConditionCode::ns => f[SF].not(),
        ConditionCode::p => f[PF].clone(),
        ConditionCode::np => f[PF].not(),
        ConditionCode::l => less,
        ConditionCode::ge => less.not(),
        ConditionCode::le => less_or_equal,
        ConditionCode::g => less_or_equal.not(),
        _ => return None,
    })
}

/// `a - b - borrow` with its flags. Unlike aarch64, carry means that it borrowed.
fn subtract(st: &mut State, a: &E, b: &E, borrow: &E) -> E {
    let (r, no_borrow, overflow) = add_with_carry(a, &b.not(), &borrow.not());
    set_result_flags(st, &r);
    st.flags[CF] = no_borrow.not();
    st.flags[OF] = overflow;
    r
}

fn add(st: &mut State, a: &E, b: &E, carry: &E) -> E {
    let (r, c, overflow) = add_with_carry(a, b, carry);
    set_result_flags(st, &r);
    st.flags[CF] = c;
    st.flags[OF] = overflow;
    r
}

/// The address that LEA computes.
fn effective_address(st: &State, i: &Instruction) -> Option<E> {
    let (base, index) = (i.memory_base(), i.memory_index());
    let w = match (base, index) {
        (Register::None, Register::None) => return None,
        (Register::None, r) | (r, _) => gpr(r)?.1,
    };
    let mut sum = E::konst(i.memory_displacement64() as u128, w);
    if base != Register::None {
        sum = sum.add(&read_reg(st, base)?);
    }
    if index != Register::None {
        let scale = i.memory_index_scale().ilog2();
        sum = sum.add(&read_reg(st, index)?.shift(Bin::Shl, scale));
    }
    Some(sum.zext(64))
}

/// How far to shift, which has to be a constant, also if it is in CL.
fn shift_count(st: &State, i: &Instruction, w: u32) -> Result<u32, Stop> {
    let count = match i.op1_kind() {
        OpKind::Register => read_reg(st, i.op1_register()).and_then(|r| r.as_const()).map(|c| c as u64),
        _ => i.try_immediate(1).ok(),
    };
    let count = count.ok_or_else(|| Stop::Unsupported("the distance is not a constant".into()))?;
    Ok(count as u32 & (w - 1))
}

fn execute(st: &mut State, i: &Instruction) -> Result<(), Stop> {
    use Mnemonic as M;
    if i.has_lock_prefix() {
        return Err(not_modelled());
    }
    if matches!(i.mnemonic(), M::Nop | M::Endbr64) {
        return Ok(());
    }
    if let Some(result) = x86_64_simd::execute(st, i) {
        return result;
    }
    match i.mnemonic() {
        // The product with RAX goes to RDX and RAX.
        M::Mul => {
            let w = operand_width(i, 0)?;
            if w < 32 {
                return Err(not_modelled());
            }
            let factor = read(st, i, 0, w)?;
            let wide = st.regs[RAX].low(w).zext(2 * w).bin(Bin::Mul, &factor.zext(2 * w));
            let high = wide.bits(w, w);
            st.regs[RAX] = wide.low(w).zext(64);
            st.regs[RDX] = high.zext(64);
            st.flags = (0..5).map(|_| st.undefined(1)).collect();
            let lost = high.is_zero().not();
            st.flags[CF] = lost.clone();
            st.flags[OF] = lost;
            return Ok(());
        }
        // RDX:RAX divided by the operand: the quotient goes to RAX and the remainder to RDX.
        // A divisor of 0, or a quotient too big for RAX, raises #DE: both are RDX >= divisor.
        M::Div if i.code() == Code::Div_rm64 => {
            let divisor = read(st, i, 0, 64)?;
            let (high, low) = (st.regs[RDX].clone(), st.regs[RAX].clone());
            let why = "raises #DE, by dividing by 0 or into a quotient wider than 64 bits";
            st.needs.push((high.ult(&divisor), why.into()));
            let quotient = if high.as_const() == Some(0) {
                low.bin(Bin::Udiv, &divisor)
            } else {
                high.concat(&low).bin(Bin::Udiv, &divisor.zext(128)).low(64)
            };
            // The high half is a multiple of 2^64, which the low 64 bits don't see.
            st.regs[RDX] = low.sub(&quotient.bin(Bin::Mul, &divisor));
            st.regs[RAX] = quotient;
            st.flags = (0..5).map(|_| st.undefined(1)).collect();
            return Ok(());
        }
        // The forms with two or three operands, which keep the low half.
        M::Imul if i.op_count() > 1 => {
            let w = operand_width(i, 0)?;
            if w < 32 {
                return Err(not_modelled());
            }
            let last = i.op_count() - 1;
            let (a, b) = (read(st, i, last - 1, w)?, read(st, i, last, w)?);
            let r = a.bin(Bin::Mul, &b);
            let wide = a.sext(2 * w).bin(Bin::Mul, &b.sext(2 * w));
            let lost = r.sext(2 * w).eq(&wide).not();
            st.flags = (0..5).map(|_| st.undefined(1)).collect();
            st.flags[CF] = lost.clone();
            st.flags[OF] = lost;
            return write(st, i, &r);
        }
        // Only the forms that move 8 bytes. PUSH reads RSP before it changes, and POP of
        // RSP keeps what it loads.
        M::Push if i.stack_pointer_increment() == -8 => {
            let v = read(st, i, 0, 64)?;
            return push(st, &v);
        }
        M::Pop if i.stack_pointer_increment() == 8 && i.op0_kind() == OpKind::Register => {
            let v = pop(st)?;
            return write(st, i, &v);
        }
        M::Leave if i.code() == Code::Leaveq => {
            st.regs[RSP] = st.regs[RBP].clone();
            st.regs[RBP] = pop(st)?;
            return Ok(());
        }
        M::Push | M::Pop | M::Leave => return Err(not_modelled()),
        _ => {}
    }
    let w = operand_width(i, 0)?;
    let zero = E::bool(false);
    let one = E::konst(1, w);

    match i.mnemonic() {
        M::Mov => {
            let v = read(st, i, 1, w)?;
            write(st, i, &v)
        }
        M::Movzx => {
            let v = read(st, i, 1, w)?.zext(w);
            write(st, i, &v)
        }
        M::Movsx | M::Movsxd => {
            let v = read(st, i, 1, w)?.sext(w);
            write(st, i, &v)
        }
        M::Lea => {
            let v = if i.is_ip_rel_memory_operand() { address(st, i)? } else { effective_address(st, i).ok_or_else(not_modelled)? };
            let v = v.low(w);
            write(st, i, &v)
        }
        M::Add | M::Adc | M::Sub | M::Sbb | M::Cmp => {
            let (a, b) = (read(st, i, 0, w)?, read(st, i, 1, w)?);
            let with_carry = matches!(i.mnemonic(), M::Adc | M::Sbb);
            let carry = if with_carry { st.flags[CF].clone() } else { zero };
            let r = match i.mnemonic() {
                M::Add | M::Adc => add(st, &a, &b, &carry),
                _ => subtract(st, &a, &b, &carry),
            };
            if i.mnemonic() == M::Cmp { Ok(()) } else { write(st, i, &r) }
        }
        M::And | M::Or | M::Xor | M::Test => {
            let (a, b) = (read(st, i, 0, w)?, read(st, i, 1, w)?);
            let r = match i.mnemonic() {
                M::Or => a.or(&b),
                M::Xor => a.xor(&b),
                _ => a.and(&b),
            };
            set_result_flags(st, &r);
            st.flags[CF] = zero.clone();
            st.flags[OF] = zero;
            if i.mnemonic() == M::Test { Ok(()) } else { write(st, i, &r) }
        }
        M::Not => {
            let r = read(st, i, 0, w)?.not();
            write(st, i, &r)
        }
        M::Neg => {
            let a = read(st, i, 0, w)?;
            let r = subtract(st, &E::konst(0, w), &a, &zero);
            write(st, i, &r)
        }
        // These two leave CF alone.
        M::Inc | M::Dec => {
            let a = read(st, i, 0, w)?;
            let carry = st.flags[CF].clone();
            let r = if i.mnemonic() == M::Inc {
                add(st, &a, &one, &zero)
            } else {
                subtract(st, &a, &one, &zero)
            };
            st.flags[CF] = carry;
            write(st, i, &r)
        }
        M::Shl | M::Shr | M::Sar | M::Rol | M::Ror if w >= 32 && shift_count(st, i, w)? == 0 => {
            // It keeps the flags, but still clears the upper half of a 32-bit register.
            let a = read(st, i, 0, w)?;
            write(st, i, &a)
        }
        M::Shl | M::Shr | M::Sar if w >= 32 => {
            let count = shift_count(st, i, w)?;
            let a = read(st, i, 0, w)?;
            let (r, carry, overflow) = match i.mnemonic() {
                M::Shl => {
                    let (r, c) = (a.shift(Bin::Shl, count), a.bit(w - count));
                    let overflow = r.msb().xor(&c);
                    (r, c, overflow)
                }
                M::Shr => (a.shift(Bin::Lshr, count), a.bit(count - 1), a.msb()),
                _ => (a.shift(Bin::Ashr, count), a.bit(count - 1), zero),
            };
            set_result_flags(st, &r);
            st.flags[CF] = carry;
            st.flags[OF] = if count == 1 { overflow } else { st.undefined(1) };
            write(st, i, &r)
        }
        // These change only CF and OF.
        M::Rol | M::Ror if w >= 32 => {
            let count = shift_count(st, i, w)?;
            let left = i.mnemonic() == M::Rol;
            let r = read(st, i, 0, w)?.ror(if left { w - count } else { count });
            let carry = if left { r.bit(0) } else { r.msb() };
            let overflow = r.msb().xor(&if left { r.bit(0) } else { r.bit(w - 2) });
            st.flags[CF] = carry;
            st.flags[OF] = if count == 1 { overflow } else { st.undefined(1) };
            write(st, i, &r)
        }
        // SETcc and CMOVcc. Anything else has no condition code, or no register to write.
        _ => {
            let holds = condition(st, i.condition_code()).ok_or_else(not_modelled)?;
            let is_set = i.op_count() == 1;
            let v = if is_set {
                holds.zext(w)
            } else {
                holds.ite(&read(st, i, 1, w)?, &read(st, i, 0, w)?)
            };
            write(st, i, &v)
        }
    }
}

/// Encodings that QEMU finds invalid and that no compiler needs, so they are refused:
/// - F6 /1 and F7 /1, an alias of TEST that Intel doesn't document.
/// - MOV of an immediate (C6 and C7) with REX.R, which Intel's manual says is ignored.
fn is_disputed(i: &Instruction, bytes: &[u8]) -> bool {
    use Code as C;
    if matches!(
        i.code(),
        C::Test_rm8_imm8_F6r1 | C::Test_rm16_imm16_F7r1 | C::Test_rm32_imm32_F7r1 | C::Test_rm64_imm32_F7r1
    ) {
        return true;
    }
    let is_prefix = |b: &u8| matches!(b, 0x26 | 0x2e | 0x36 | 0x3e | 0x40..=0x4f | 0x64..=0x67 | 0xf2 | 0xf3);
    let opcode = bytes.iter().position(|b| !is_prefix(b));
    opcode.is_some_and(|at| {
        // Intel ignores this prefix of a branch, and AMD cuts the target to 16 bits.
        if bytes[..at].contains(&0x66) && i.flow_control() != FlowControl::Next {
            return true;
        }
        // The address of something in the program, cut to 32 bits.
        if i.memory_base() == Register::EIP {
            return true;
        }
        matches!(bytes[at], 0xc6 | 0xc7) && bytes[..at].iter().any(|b| b & 0xf4 == 0x44)
    })
}

pub fn step(code: &Bytes, pc: u64, entry: &State, st: &mut State) -> Result<Next, Stop> {
    let bytes = usize::try_from(pc).ok().and_then(|at| code.bytes.get(at..)).filter(|b| !b.is_empty());
    let bytes = bytes
        .ok_or_else(|| Stop::Unsupported(format!("no instruction at offset {pc:#x}")))?;
    let i = Decoder::with_ip(64, bytes, pc, DecoderOptions::NONE).decode();
    let next = if i.is_invalid() || is_disputed(&i, &bytes[..i.len()]) {
        Err(not_modelled())
    } else {
        match ip_relative(code, &i, pc, st) {
            Ok(address) => {
                st.ip_relative = address;
                control(code, &i, entry, st)
            }
            Err(stop) => Err(stop),
        }
    };
    next.map_err(|stop| stop.at(format!("x86-64 instruction {:?}", i.code()), pc))
}

/// The address that an operand relative to RIP has, or the target of a call or jump that the
/// linker fills in. Fails if it fills in something else.
fn ip_relative(code: &Bytes, i: &Instruction, pc: u64, st: &mut State) -> Result<Option<E>, Stop> {
    let is_near = i.is_call_near() || i.is_jmp_short_or_near();
    let Some((at, link)) = code.link(pc, i.len()) else {
        if !i.is_ip_rel_memory_operand() {
            return Ok(None);
        }
        // Addresses in `i` are relative to the function's start.
        let place = code.place(i.memory_displacement64());
        return Ok(Some(match place {
            Some(place) => st.address_of(&place),
            None => st.global(),
        }));
    };
    let place = match link.kind {
        LinkKind::Relative => &link.place,
        LinkKind::RelativeGot => &link.got,
        LinkKind::Jump if is_near => return Err(call(Some(&link.name))),
        _ => return Err(Stop::Unsupported(format!("it uses {}", link.name))),
    };
    if !is_near && !i.is_ip_rel_memory_operand() {
        return Err(Stop::Unsupported(format!("it uses {}", link.name)));
    }
    // The linker makes it relative to where it is, and the processor to the next instruction.
    let offset = place.offset.wrapping_add(link.addend).wrapping_add((i.next_ip() - at) as i64);
    Ok(Some(st.address_of(&Place { area: place.area.clone(), offset })))
}

fn control(code: &Bytes, i: &Instruction, entry: &State, st: &mut State) -> Result<Next, Stop> {
    // Calls, and jumps out of the function, which are calls that return to its caller.
    let after = i.is_call_near() || i.is_call_near_indirect();
    let after = after.then(|| i.next_ip());
    if matches!(i.code(), Code::Call_rm64 | Code::Jmp_rm64) {
        let to = read(st, i, 0, 64)?;
        return Ok(Next::Call { to, after });
    }
    if matches!(i.code(), Code::Call_rel32_64 | Code::Jmp_rel32_64) {
        let target = i.near_branch_target();
        let outside = || code.place(target).filter(|_| after.is_some() || !code.contains(target));
        if let Some(to) = st.ip_relative.clone().or_else(|| outside().map(|place| st.address_of(&place))) {
            return Ok(Next::Call { to, after });
        }
        if after.is_some() {
            return Err(call(None));
        }
    }
    if i.code() == Code::Retnq && st.nested {
        return Ok(Next::Back { to: pop(st)? });
    }
    if i.code() == Code::Retnq {
        // `State::store` refuses to touch the return address, so it is intact if RSP
        // points to it.
        return Ok(Next::Return { valid: st.regs[RSP].eq(&entry.regs[RSP]) });
    }
    if i.is_jmp_short_or_near() {
        return Ok(Next::Goto(i.near_branch_target()));
    }
    if i.is_jcc_short_or_near() {
        let cond = condition(st, i.condition_code()).ok_or_else(not_modelled)?;
        return Ok(Next::Branch { cond, taken: i.near_branch_target(), otherwise: i.next_ip() });
    }
    execute(st, i)?;
    Ok(Next::Goto(i.next_ip()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solver::{Answer, prove};

    #[test]
    fn a_narrow_write_keeps_the_rest() {
        for w in [8, 16] {
            let (old, v) = (E::var("old", 64), E::var("v", w));
            let mask = E::konst((1 << w) - 1, 64).not();
            let same = with_low(&old, &v).equals(&old.and(&mask).or(&v.zext(64)));
            assert!(matches!(prove(&same, 10), Ok(Answer::Proven)), "{w} bits");
        }
    }
}
