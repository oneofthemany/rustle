//! Integer SSE2 instructions. The upper halves of YMM registers are not modelled, and
//! neither are the instructions that can see them.

use super::memory::join;
use super::x86_64::{address, read_reg};
use super::{State, Stop, lanes, lanewise, not_modelled};
use crate::expr::E;
use iced_x86::{Code, Instruction, OpKind, Register};

fn xmm(r: Register) -> Option<usize> {
    r.is_xmm().then(|| r.number())
}

/// Reads the low `w` bits of operand `op`, which is a register or memory.
fn read(st: &mut State, i: &Instruction, op: u32, w: u32) -> Result<E, Stop> {
    if i.op_kind(op) == OpKind::Memory {
        let at = address(st, i)?;
        return st.load(&at, w / 8);
    }
    let r = i.op_register(op);
    match xmm(r) {
        Some(n) => Ok(st.vectors[n].low(w)),
        None => read_reg(st, r).ok_or_else(not_modelled),
    }
}

/// Moves `w` bits. The rest of a register that is written becomes zero.
fn mov(st: &mut State, i: &Instruction, w: u32) -> Result<(), Stop> {
    let v = read(st, i, 1, w)?;
    if i.op0_kind() == OpKind::Memory {
        let at = address(st, i)?;
        return st.store(&at, &v);
    }
    match xmm(i.op0_register()) {
        Some(n) => st.vectors[n] = v.zext(128),
        None => st.regs[i.op0_register().full_register().number()] = v.zext(64),
    }
    Ok(())
}

/// Runs an instruction, or gives `None` if it isn't one of those that are modelled.
pub fn execute(st: &mut State, i: &Instruction) -> Option<Result<(), Stop>> {
    use Code as C;
    let bits = |f: fn(&E, &E) -> E| (128, f);
    let (w, f): (u32, fn(&E, &E) -> E) = match i.code() {
        C::Movdqu_xmm_xmmm128 | C::Movdqu_xmmm128_xmm | C::Movups_xmm_xmmm128 | C::Movups_xmmm128_xmm => {
            return Some(mov(st, i, 128));
        }
        // These need an aligned address, unless they are between registers.
        C::Movdqa_xmm_xmmm128 | C::Movdqa_xmmm128_xmm | C::Movaps_xmm_xmmm128 | C::Movaps_xmmm128_xmm
            if i.op0_kind() == OpKind::Register && i.op1_kind() == OpKind::Register =>
        {
            return Some(mov(st, i, 128));
        }
        // In memory, an address that is not a multiple of 16 raises #GP.
        C::Movdqa_xmm_xmmm128 | C::Movdqa_xmmm128_xmm | C::Movaps_xmm_xmmm128 | C::Movaps_xmmm128_xmm => {
            let at = match address(st, i) {
                Ok(at) => at,
                Err(stop) => return Some(Err(stop)),
            };
            st.needs.push((at.low(4).is_zero(), "an address not aligned to 16 bytes raises #GP".into()));
            return Some(mov(st, i, 128));
        }
        C::Movd_xmm_rm32 | C::Movd_rm32_xmm => return Some(mov(st, i, 32)),
        C::Movq_xmm_rm64 | C::Movq_rm64_xmm | C::Movq_xmm_xmmm64 | C::Movq_xmmm64_xmm => return Some(mov(st, i, 64)),
        C::Pshufd_xmm_xmmm128_imm8 if i.op1_kind() == OpKind::Register => {
            let from = lanes(&st.vectors[xmm(i.op1_register())?], 32);
            let picks = (0..4).map(|lane| from[(i.immediate8() >> (lane * 2) & 3) as usize].clone());
            st.vectors[xmm(i.op0_register())?] = join(picks);
            return Some(Ok(()));
        }
        C::Paddb_xmm_xmmm128 => (8, E::add),
        C::Paddw_xmm_xmmm128 => (16, E::add),
        C::Paddd_xmm_xmmm128 => (32, E::add),
        C::Paddq_xmm_xmmm128 => (64, E::add),
        C::Psubb_xmm_xmmm128 => (8, E::sub),
        C::Psubw_xmm_xmmm128 => (16, E::sub),
        C::Psubd_xmm_xmmm128 => (32, E::sub),
        C::Psubq_xmm_xmmm128 => (64, E::sub),
        C::Pand_xmm_xmmm128 | C::Andps_xmm_xmmm128 => bits(E::and),
        C::Por_xmm_xmmm128 | C::Orps_xmm_xmmm128 => bits(E::or),
        C::Pxor_xmm_xmmm128 | C::Xorps_xmm_xmmm128 => bits(E::xor),
        C::Pandn_xmm_xmmm128 => bits(|a, b| a.not().and(b)),
        _ => return None,
    };
    // An operand in memory would have to be aligned.
    let (to, from) = (xmm(i.op0_register())?, xmm(i.op_register(1))?);
    st.vectors[to] = lanewise(&st.vectors[to], &st.vectors[from], w, f);
    Some(Ok(()))
}
