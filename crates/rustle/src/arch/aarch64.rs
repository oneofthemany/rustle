//! Decoder and semantics for the integer A64 instructions, with loads and stores.
//! `tests/cpu_aarch64.rs` compares them with a real processor.

use super::{Next, State, Stop, aarch64_simd, add_with_carry, call, not_modelled};
use crate::code::{Code, Link, LinkKind};
use crate::expr::{Bin, E};

const LR: usize = 30;
const SP: usize = 31;

struct Insn(u32);

impl Insn {
    fn field(&self, lo: u32, width: u32) -> u32 {
        (self.0 >> lo) & ((1 << width) - 1)
    }
    fn bit(&self, i: u32) -> bool {
        self.field(i, 1) == 1
    }
    fn reg(&self, lo: u32) -> usize {
        self.field(lo, 5) as usize
    }
    fn signed_field(&self, lo: u32, width: u32) -> i64 {
        let shift = 32 - width;
        (((self.field(lo, width) << shift) as i32) >> shift) as i64
    }
    /// The target of a branch, which is a signed count of instructions from `pc`.
    fn target(&self, pc: u64, lo: u32, width: u32) -> u64 {
        pc.wrapping_add_signed(self.signed_field(lo, width) * 4)
    }
}

/// Reads a register, where number 31 is the zero register.
fn x(st: &State, r: usize, w: u32) -> E {
    if r == 31 { E::konst(0, w) } else { st.regs[r].low(w) }
}

/// Writes a register, where number 31 discards the value.
fn set_x(st: &mut State, r: usize, v: &E) {
    if r != 31 {
        st.regs[r] = v.zext(64);
    }
}

fn set_nz(st: &mut State, r: &E) {
    st.flags[0] = r.msb();
    st.flags[1] = r.is_zero();
}

fn condition(st: &State, cond: u32) -> E {
    let [n, z, c, v] = &st.flags[..] else { unreachable!() };
    let ge = n.eq(v);
    let base = match cond >> 1 {
        0 => z.clone(),
        1 => c.clone(),
        2 => n.clone(),
        3 => v.clone(),
        4 => c.and(&z.not()),
        5 => ge,
        6 => ge.and(&z.not()),
        _ => return E::bool(true),
    };
    if cond & 1 == 1 { base.not() } else { base }
}

fn shifted(v: &E, kind: u32, by: u32) -> E {
    match kind {
        0 => v.shift(Bin::Shl, by),
        1 => v.shift(Bin::Lshr, by),
        2 => v.shift(Bin::Ashr, by),
        _ => v.ror(by),
    }
}

/// The immediate of AND, ORR, EOR and ANDS: a run of ones, rotated and repeated.
fn bitmask_immediate(n: u32, imms: u32, immr: u32, w: u32) -> Option<u128> {
    let key = (n << 6) | (!imms & 0x3f);
    let len = key.checked_ilog2().filter(|&l| l >= 1)?;
    let size = 1 << len;
    let (s, r) = (imms & (size - 1), immr & (size - 1));
    if size > w || s == size - 1 {
        return None;
    }
    let element = E::konst((1 << (s + 1)) - 1, size).ror(r).as_const()?;
    Some((0..w / size).fold(0, |acc, i| acc | element << (i * size)))
}

/// Applies AND, ORR, EOR or ANDS.
fn logical(st: &mut State, opc: u32, a: &E, b: &E) -> E {
    match opc {
        0 => a.and(b),
        1 => a.or(b),
        2 => a.xor(b),
        _ => {
            let r = a.and(b);
            set_nz(st, &r);
            st.flags[2] = E::bool(false);
            st.flags[3] = E::bool(false);
            r
        }
    }
}

/// `a + b`, or `a - b` as `a + !b + 1`, so a subtraction sets carry if it does not borrow.
fn add_sub(st: &mut State, sub: bool, set_flags: bool, a: &E, b: &E, carry: &E) -> E {
    let b = if sub { b.not() } else { b.clone() };
    let (r, c, v) = add_with_carry(a, &b, carry);
    if set_flags {
        set_nz(st, &r);
        st.flags[2] = c;
        st.flags[3] = v;
    }
    r
}

#[derive(PartialEq)]
enum Index {
    /// `[base, #offset]`
    Offset,
    /// `[base, #offset]!`
    Pre,
    /// `[base], #offset`
    Post,
}

/// Extends the low bits of a register as `option` says: UXTB to UXTX, then SXTB to SXTX.
fn extended(v: &E, option: u32, w: u32) -> E {
    let part = v.low((8 << (option & 3)).min(w));
    if option & 4 == 0 { part.zext(w) } else { part.sext(w) }
}

/// Does `access` at the address that `base` and `offset` give, and updates the base.
fn with_address(
    st: &mut State,
    base: usize,
    offset: &E,
    index: Index,
    access: impl FnOnce(&mut State, &E) -> Result<(), Stop>,
) -> Result<(), Stop> {
    let old = st.regs[base].clone();
    if base == SP && old.as_var_plus(&st.stack_base).is_some_and(|at| at % 16 != 0) {
        return Err(Stop::Fault("uses a stack pointer that is not aligned to 16 bytes".into()));
    }
    let new = old.add(offset);
    // The access and the update are one step to a signal handler, so the lower of the two
    // stack pointers protects the access: update before a push, and after a pop.
    if index == Index::Pre {
        st.regs[base] = new.clone();
    }
    access(st, if index == Index::Post { &old } else { &new })?;
    if index == Index::Post {
        st.regs[base] = new;
    }
    Ok(())
}

/// Loads and stores. `None` if it isn't one that is modelled.
fn load_store(i: &Insn, st: &mut State) -> Option<Result<(), Stop>> {
    let (rt, rn) = (i.reg(0), i.reg(5));
    let constant = |offset: i64| E::konst(offset as u128, 64);
    // LDP and STP.
    if i.0 & 0x3a00_0000 == 0x2800_0000 {
        let vector = i.bit(26);
        let w = match (i.field(30, 2), vector) {
            (0, _) => 32,
            (2, false) | (1, true) => 64,
            (2, true) => 128,
            _ => return None,
        };
        let index = match i.field(23, 2) {
            1 => Index::Post,
            2 => Index::Offset,
            3 => Index::Pre,
            _ => return None,
        };
        let (rt2, load) = (i.reg(10), i.bit(22));
        // The manual leaves these unpredictable.
        let updates = !vector && index != Index::Offset && rn != SP && (rt == rn || rt2 == rn);
        if updates || load && rt == rt2 {
            return None;
        }
        let size = w / 8;
        let offset = constant(i.signed_field(15, 7) * size as i64);
        return Some(with_address(st, rn, &offset, index, |st, at| {
            let second = at.add(&E::konst(size as u128, 64));
            if load {
                let (a, b) = (st.load(at, size)?, st.load(&second, size)?);
                if vector {
                    st.vectors[rt] = a.zext(128);
                    st.vectors[rt2] = b.zext(128);
                    return Ok(());
                }
                set_x(st, rt, &a);
                set_x(st, rt2, &b);
                Ok(())
            } else {
                let get = |r: usize| if vector { st.vectors[r].low(w) } else { x(st, r, w) };
                let (a, b) = (get(rt), get(rt2));
                st.store(at, &a)?;
                st.store(&second, &b)
            }
        }));
    }

    // LDR, STR and their narrower forms. The 16-byte form is only for vector registers.
    let vector = i.bit(26);
    let scale = if vector && i.bit(23) { 4 } else { i.field(30, 2) };
    if scale == 4 && i.field(30, 2) != 0 {
        return None;
    }
    let (offset, index) = if i.0 & 0x3b00_0000 == 0x3900_0000 {
        (constant((i.field(10, 12) << scale) as i64), Index::Offset)
    } else if i.0 & 0x3b20_0c00 == 0x3820_0800 {
        // A register offset, which is scaled if bit 12 is set.
        let option = i.field(13, 3);
        if option & 2 == 0 {
            return None;
        }
        let offset = extended(&x(st, i.reg(16), 64), option, 64);
        (offset.shift(Bin::Shl, if i.bit(12) { scale } else { 0 }), Index::Offset)
    } else if i.0 & 0x3b20_0000 == 0x3800_0000 {
        let index = match i.field(10, 2) {
            0 => Index::Offset,
            1 => Index::Post,
            3 => Index::Pre,
            _ => return None,
        };
        (constant(i.signed_field(12, 9)), index)
    } else {
        return None;
    };
    let size = 1 << scale;
    if vector {
        let load = i.bit(22);
        return Some(with_address(st, rn, &offset, index, |st, at| {
            if load {
                st.vectors[rt] = st.load(at, size)?.zext(128);
                return Ok(());
            }
            let value = st.vectors[rt].low(size * 8);
            st.store(at, &value)
        }));
    }
    if index != Index::Offset && rn != SP && rt == rn {
        return None;
    }
    // How wide the loaded value is sign-extended, if it is.
    let sign_extended = match (i.field(22, 2), scale) {
        (0, _) => {
            return Some(with_address(st, rn, &offset, index, |st, at| {
                let value = x(st, rt, 64).low(size * 8);
                st.store(at, &value)
            }));
        }
        (1, _) => None,
        (2, 0..=2) => Some(64),
        (3, 0..=1) => Some(32),
        _ => return None,
    };
    Some(with_address(st, rn, &offset, index, |st, at| {
        let value = st.load(at, size)?;
        let value = sign_extended.map_or(value.clone(), |w| value.sext(w));
        set_x(st, rt, &value);
        Ok(())
    }))
}

pub fn step(code: &Code, pc: u64, entry: &State, st: &mut State) -> Result<Next, Stop> {
    let bytes = usize::try_from(pc).ok().and_then(|at| code.bytes.get(at..at.checked_add(4)?));
    let bytes = bytes
        .ok_or_else(|| Stop::Unsupported(format!("no instruction at offset {pc:#x}")))?;
    let i = Insn(u32::from_le_bytes(bytes.try_into().unwrap()));
    let next = match code.link(pc, 4) {
        Some((_, link)) => linked(&i, link, pc, entry, st),
        None => jump(&i, code, pc, st).unwrap_or_else(|| execute(&i, pc, entry, st)),
    };
    next
        .map_err(|stop| stop.at(format!("aarch64 instruction {:08x}", i.0), pc))
}

const BL: u32 = 0b100101;
const B: u32 = 0b000101;

/// Calls and jumps out of the function, and addresses, in an executable.
fn jump(i: &Insn, code: &Code, pc: u64, st: &mut State) -> Option<Result<Next, Stop>> {
    let target = i.target(pc, 0, 26);
    let after = match i.0 >> 26 {
        BL => Some(pc + 4),
        B if !code.contains(target) => None,
        // ADR and ADRP. Executables are loaded at a multiple of the page size.
        _ if i.0 & 0x1f00_0000 == 0x1000_0000 => {
            let distance = i.signed_field(5, 19) << 2 | i.field(29, 2) as i64;
            let address = match code.place(pc) {
                Some(mut at) if i.bit(31) => {
                    at.offset = (at.offset & !0xfff).wrapping_add(distance << 12);
                    st.address_of(&at)
                }
                Some(mut at) => {
                    at.offset = at.offset.wrapping_add(distance);
                    st.address_of(&at)
                }
                None => st.global(),
            };
            set_x(st, i.reg(0), &address);
            return Some(Ok(Next::Goto(pc + 4)));
        }
        _ => return None,
    };
    let to = code.place(target).map(|place| st.address_of(&place));
    // Without any executable, a jump out is just wrong.
    if to.is_none() && after.is_none() {
        return None;
    }
    Some(to.map(|to| Next::Call { to, after }).ok_or_else(|| call(None)))
}

/// Runs an instruction that the linker will complete.
fn linked(i: &Insn, link: &Link, pc: u64, entry: &State, st: &mut State) -> Result<Next, Stop> {
    let unsupported = || Stop::Unsupported(format!("it uses {}", link.name));
    let (rd, rn) = (i.reg(0), i.reg(5));
    if link.kind == LinkKind::Jump && matches!(i.0 >> 26, B | BL) {
        if link.place.area.is_empty() {
            return Err(call(Some(&link.name)));
        }
        let to = st.address_of(&link.target());
        return Ok(Next::Call { to, after: (i.0 >> 26 == BL).then_some(pc + 4) });
    }
    if link.place.area.is_empty() {
        return Err(unsupported());
    }
    let (symbol, slot) = (st.address_of(&link.target()), st.address_of(&link.got));
    // The page of an address, which only the instruction for the rest of it can use.
    let page = |st: &State, of: &E| {
        let (name, offset) = of.as_any_var_plus().expect("the address of a place");
        E::var(format!("{}_page_{:x}", name.replacen(&st.names, &format!("{}_global", st.names), 1), offset), 64)
    };
    match link.kind {
        LinkKind::Page | LinkKind::PageGot if i.0 & 0x9f00_0000 == 0x9000_0000 => {
            let of = if link.kind == LinkKind::Page { &symbol } else { &slot };
            let page = page(st, of);
            set_x(st, rd, &page);
            Ok(Next::Goto(pc + 4))
        }
        LinkKind::Low | LinkKind::LowGot if rn != SP => {
            let address = if link.kind == LinkKind::Low { &symbol } else { &slot };
            if !st.regs[rn].same(&page(st, address)) {
                return Err(unsupported());
            }
            // ADD of an immediate, which is 0 until it is linked.
            if i.0 & 0xffff_fc00 == 0x9100_0000 && rd != SP {
                set_x(st, rd, address);
                return Ok(Next::Goto(pc + 4));
            }
            // LDR with an offset that is 0 until then.
            if i.0 & 0x3b40_0000 != 0x3940_0000 && i.0 & 0x3bc0_0000 != 0x39c0_0000 || i.field(10, 12) != 0 {
                return Err(unsupported());
            }
            let before = std::mem::replace(&mut st.regs[rn], address.clone());
            let next = execute(i, pc, entry, st);
            if rd != rn || i.bit(26) {
                st.regs[rn] = before;
            }
            next
        }
        _ => Err(unsupported()),
    }
}

fn execute(i: &Insn, pc: u64, entry: &State, st: &mut State) -> Result<Next, Stop> {
    if let Some(result) = load_store(i, st) {
        return result.map(|()| Next::Goto(pc + 4));
    }
    // All other instructions on vectors, and on floating-point numbers.
    if i.field(25, 3) == 0b111 {
        return aarch64_simd::execute(i.0, st).map(|()| Next::Goto(pc + 4)).ok_or_else(not_modelled);
    }

    let w = if i.bit(31) { 64 } else { 32 };
    let (rd, rn, rm) = (i.reg(0), i.reg(5), i.reg(16));
    let next = Next::Goto(pc + 4);

    // Control flow.
    if i.0 & 0xfc00_0000 == 0x1400_0000 {
        return Ok(Next::Goto(i.target(pc, 0, 26)));
    }
    let branch = |cond: E, taken| Ok(Next::Branch { cond, taken, otherwise: pc + 4 });
    if i.0 & 0xff00_0010 == 0x5400_0000 {
        return branch(condition(st, i.field(0, 4)), i.target(pc, 5, 19));
    }
    if i.0 & 0x7e00_0000 == 0x3400_0000 {
        let zero = x(st, rd, w).is_zero();
        return branch(if i.bit(24) { zero.not() } else { zero }, i.target(pc, 5, 19));
    }
    if i.0 & 0x7e00_0000 == 0x3600_0000 {
        let bit = x(st, rd, 64).bit((i.field(31, 1) << 5) | i.field(19, 5));
        return branch(if i.bit(24) { bit } else { bit.not() }, i.target(pc, 5, 14));
    }
    if i.0 & 0xffff_fc1f == 0xd65f_0000 {
        let to = x(st, rn, 64);
        return Ok(if st.nested { Next::Back { to } } else { Next::Return { valid: to.eq(&entry.regs[LR]) } });
    }
    // NOP and BTI.
    if i.0 == 0xd503_201f || i.0 & 0xffff_ff3f == 0xd503_241f {
        return Ok(next);
    }

    let (opc, s) = (i.field(29, 2), i.bit(29));
    let sub = i.bit(30);
    match i.field(23, 6) {
        // ADD and SUB of an immediate, where register 31 is SP unless it's a flag-setting target.
        0b100010 => {
            let imm = i.field(10, 12) << if i.bit(22) { 12 } else { 0 };
            let a = st.regs[rn].low(w);
            let r = add_sub(st, sub, s, &a, &E::konst(imm as u128, w), &E::bool(sub));
            if s { set_x(st, rd, &r) } else { st.regs[rd] = r.zext(64) }
            return Ok(next);
        }
        // AND, ORR, EOR and ANDS of an immediate.
        0b100100 => {
            let imm = bitmask_immediate(i.field(22, 1), i.field(10, 6), i.field(16, 6), w)
                .ok_or_else(not_modelled)?;
            let r = logical(st, opc, &x(st, rn, w), &E::konst(imm, w));
            if opc == 3 { set_x(st, rd, &r) } else { st.regs[rd] = r.zext(64) }
            return Ok(next);
        }
        // MOVN, MOVZ and MOVK.
        0b100101 => {
            let shift = i.field(21, 2) * 16;
            if shift >= w || opc == 1 {
                return Err(not_modelled());
            }
            let imm = E::konst((i.field(5, 16) as u128) << shift, w);
            let r = match opc {
                0 => imm.not(),
                2 => imm,
                _ => x(st, rd, w).and(&E::konst(0xffff << shift, w).not()).or(&imm),
            };
            set_x(st, rd, &r);
            return Ok(next);
        }
        // SBFM, BFM and UBFM, which include ASR, LSR and LSL by a constant.
        0b100110 => {
            let (r, s) = (i.field(16, 6), i.field(10, 6));
            if opc == 3 || i.bit(22) != i.bit(31) || r >= w || s >= w {
                return Err(not_modelled());
            }
            let (lo, len, pos) = if s >= r { (r, s - r + 1, 0) } else { (0, s + 1, w - r) };
            let field = x(st, rn, w).bits(lo, len);
            let r = match opc {
                0 => field.sext(w).shift(Bin::Shl, pos),
                1 => {
                    let hole = E::konst((1 << len) - 1, w).shift(Bin::Shl, pos);
                    x(st, rd, w).and(&hole.not()).or(&field.zext(w).shift(Bin::Shl, pos))
                }
                _ => field.zext(w).shift(Bin::Shl, pos),
            };
            set_x(st, rd, &r);
            return Ok(next);
        }
        _ => {}
    }

    let amount = i.field(10, 6);
    match i.field(24, 5) {
        // AND, ORR, EOR, ANDS and their negated forms, of a shifted register.
        0b01010 if amount < w => {
            let b = shifted(&x(st, rm, w), i.field(22, 2), amount);
            let b = if i.bit(21) { b.not() } else { b };
            let r = logical(st, opc, &x(st, rn, w), &b);
            set_x(st, rd, &r);
            return Ok(next);
        }
        // ADD and SUB of an extended register, where register 31 is SP as with an immediate.
        0b01011 if i.field(21, 3) == 1 && amount & 7 <= 4 => {
            let b = extended(&x(st, rm, w), i.field(13, 3), w).shift(Bin::Shl, amount & 7);
            let a = st.regs[rn].low(w);
            let r = add_sub(st, sub, s, &a, &b, &E::bool(sub));
            if s { set_x(st, rd, &r) } else { st.regs[rd] = r.zext(64) }
            return Ok(next);
        }
        // EXTR, which is ROR by a constant if both registers are the same.
        0b10011 if i.0 & 0x7fa0_0000 == 0x1380_0000 && i.bit(22) == i.bit(31) && amount < w => {
            let r = x(st, rn, w).concat(&x(st, rm, w)).bits(amount, w);
            set_x(st, rd, &r);
            return Ok(next);
        }
        // ADD and SUB of a shifted register.
        0b01011 if amount < w && !i.bit(21) && i.field(22, 2) != 3 => {
            let b = shifted(&x(st, rm, w), i.field(22, 2), amount);
            let r = add_sub(st, sub, s, &x(st, rn, w), &b, &E::bool(sub));
            set_x(st, rd, &r);
            return Ok(next);
        }
        _ => {}
    }

    // UMULH and SMULH, the upper half of a product.
    if i.0 & 0xff60_fc00 == 0x9b40_7c00 {
        let wide = |r: usize| if i.bit(23) { x(st, r, 64).zext(128) } else { x(st, r, 64).sext(128) };
        let r = wide(rn).bin(Bin::Mul, &wide(rm)).bits(64, 64);
        set_x(st, rd, &r);
        return Ok(next);
    }
    // MADD and MSUB, which include MUL.
    if i.0 & 0x7fe0_0000 == 0x1b00_0000 {
        let product = x(st, rn, w).bin(Bin::Mul, &x(st, rm, w));
        let a = x(st, i.reg(10), w);
        let r = if i.bit(15) { a.sub(&product) } else { a.add(&product) };
        set_x(st, rd, &r);
        return Ok(next);
    }

    let cond = i.field(12, 4);
    match i.field(21, 8) {
        // UDIV, where division by zero gives zero.
        0b11010110 if opc == 0 && amount == 0b000010 => {
            let (a, b) = (x(st, rn, w), x(st, rm, w));
            let r = b.is_zero().ite(&E::konst(0, w), &a.bin(Bin::Udiv, &b));
            set_x(st, rd, &r);
            Ok(next)
        }
        // ADC and SBC.
        0b11010000 if amount == 0 => {
            let carry = st.flags[2].clone();
            let r = add_sub(st, sub, s, &x(st, rn, w), &x(st, rm, w), &carry);
            set_x(st, rd, &r);
            Ok(next)
        }
        // CCMN and CCMP.
        0b11010010 if s && !i.bit(10) && !i.bit(4) => {
            let b = if i.bit(11) { E::konst(rm as u128, w) } else { x(st, rm, w) };
            let holds = condition(st, cond);
            add_sub(st, sub, true, &x(st, rn, w), &b, &E::bool(sub));
            for f in 0..4 {
                st.flags[f] = holds.ite(&st.flags[f], &E::bool(i.bit(3 - f as u32)));
            }
            Ok(next)
        }
        // CSEL, CSINC, CSINV and CSNEG.
        0b11010100 if !s && !i.bit(11) => {
            let b = x(st, rm, w);
            let b = if sub { b.not() } else { b };
            let b = if i.bit(10) { b.add(&E::konst(1, w)) } else { b };
            let r = condition(st, cond).ite(&x(st, rn, w), &b);
            set_x(st, rd, &r);
            Ok(next)
        }
        // LSLV, LSRV and ASRV.
        0b11010110 if opc == 0 && matches!(amount, 0b001000..=0b001010) => {
            let by = x(st, rm, w).and(&E::konst(w as u128 - 1, w));
            let op = [Bin::Shl, Bin::Lshr, Bin::Ashr][amount as usize & 3];
            let r = x(st, rn, w).bin(op, &by);
            set_x(st, rd, &r);
            Ok(next)
        }
        _ => Err(not_modelled()),
    }
}
