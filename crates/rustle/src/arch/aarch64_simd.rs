//! Integer instructions on the vector registers of aarch64. Loads and stores are in
//! `aarch64.rs`.

use super::memory::join;
use super::{State, lanes, lanewise};
use crate::expr::E;

/// The size of a lane, which the lowest set bit of `imm5` gives, and which lane it is.
fn lane(imm5: u32) -> Option<(u32, u32)> {
    let log = imm5.trailing_zeros();
    (log < 4).then(|| (8 << log, imm5 >> (log + 1)))
}

/// The immediate of MOVI and MVNI, for one 64-bit half.
fn immediate(op: u32, cmode: u32, byte: u64) -> Option<u64> {
    let repeat = |v: u64, w: u32| (0..64 / w).fold(0, |all, i| all | v << (i * w));
    let v = match cmode {
        0b0000 | 0b0010 | 0b0100 | 0b0110 => repeat(byte << (cmode * 4), 32),
        0b1000 | 0b1010 => repeat(byte << ((cmode & 2) * 4), 16),
        0b1110 if op == 0 => return Some(repeat(byte, 8)),
        // Each bit makes a byte.
        0b1110 => return Some((0..8).fold(0, |v, i| v | (byte >> i & 1) * 0xff << (i * 8))),
        // The others are ORR, BIC, FMOV, and MOVI with ones shifted in.
        _ => return None,
    };
    Some(if op == 1 { !v } else { v })
}

/// Runs an instruction, or gives `None` if it isn't one of those that are modelled.
pub fn execute(insn: u32, st: &mut State) -> Option<()> {
    let field = |lo: u32, width: u32| (insn >> lo) & ((1 << width) - 1);
    let (rd, rn, rm) = (field(0, 5) as usize, field(5, 5) as usize, field(16, 5) as usize);
    let general = |st: &State, r: usize| if r == 31 { E::konst(0, 64) } else { st.regs[r].clone() };
    // Whether it works on 128 bits. If not, it uses the low half and clears the high one.
    let whole = field(30, 1) == 1;
    let width = if whole { 128 } else { 64 };
    let size = 8 << field(22, 2);

    // FMOV between a general and a vector register.
    match insn & 0xffff_fc00 {
        0x1e26_0000 | 0x9e66_0000 => {
            let w = if insn >> 31 == 1 { 64 } else { 32 };
            if rd != 31 {
                st.regs[rd] = st.vectors[rn].low(w).zext(64);
            }
            return Some(());
        }
        0x1e27_0000 | 0x9e67_0000 => {
            let w = if insn >> 31 == 1 { 64 } else { 32 };
            st.vectors[rd] = general(st, rn).low(w).zext(128);
            return Some(());
        }
        _ => {}
    }

    // MOVI and MVNI.
    if insn & 0x9ff8_0c00 == 0x0f00_0400 {
        let byte = (field(16, 3) << 5 | field(5, 5)) as u64;
        let half = immediate(field(29, 1), field(12, 4), byte)?;
        // The 64-bit form without Q is for a D register, and does the same.
        let half = E::konst(half as u128, 64);
        st.vectors[rd] = if whole { half.concat(&half) } else { half.zext(128) };
        return Some(());
    }

    match insn & 0xbfe0_fc00 {
        // DUP of a lane, and of a general register.
        0x0e00_0400 | 0x0e00_0c00 => {
            let (w, index) = lane(field(16, 5))?;
            if w == 64 && !whole {
                return None;
            }
            let from_lane = insn & 0x0800 == 0;
            let v = if from_lane { st.vectors[rn].bits(index * w, w) } else { general(st, rn).low(w) };
            st.vectors[rd] = join((0..width / w).map(|_| v.clone())).zext(128);
            return Some(());
        }
        // INS from a general register.
        0x0e00_1c00 if whole => {
            let (w, index) = lane(field(16, 5))?;
            let mut all = lanes(&st.vectors[rd], w);
            all[index as usize] = general(st, rn).low(w);
            st.vectors[rd] = join(all);
            return Some(());
        }
        // UMOV to a general register: W for lanes of up to 32 bits, X for those of 64.
        0x0e00_3c00 => {
            let (w, index) = lane(field(16, 5))?;
            if (w == 64) != whole {
                return None;
            }
            if rd != 31 {
                st.regs[rd] = st.vectors[rn].bits(index * w, w).zext(64);
            }
            return Some(());
        }
        _ => {}
    }

    let (a, b) = (st.vectors[rn].low(width), st.vectors[rm].low(width));
    let r = match insn & 0xbf20_fc00 {
        // ADD and SUB of lanes.
        0x0e20_8400 if size < width => lanewise(&a, &b, size, E::add),
        0x2e20_8400 if size < width => lanewise(&a, &b, size, E::sub),
        // AND, BIC, ORR, ORN and EOR.
        0x0e20_1c00 => match field(22, 2) {
            0 => a.and(&b),
            1 => a.and(&b.not()),
            2 => a.or(&b),
            _ => a.or(&b.not()),
        },
        0x2e20_1c00 if field(22, 2) == 0 => a.xor(&b),
        // ADDV, the sum of all lanes. Two lanes of 32 bits are not allowed.
        0x0e20_b800 if rm == 0b10001 && size < 32 || insn & 0xffff_fc00 == 0x4eb1_b800 => {
            lanes(&a, size).into_iter().reduce(|x, y| x.add(&y))?
        }
        // CNT, how many bits of each byte are set.
        0x0e20_5800 if insn & 0x00ff_0000 == 0x0020_0000 => {
            let ones = |byte: &E| (0..8).map(|i| byte.bit(i).zext(8)).reduce(|x, y| x.add(&y)).expect("8 bits");
            join(lanes(&a, 8).iter().map(ones))
        }
        // UADDLV, the sum of all lanes in twice as many bits.
        0x2e20_3800 if rm == 0b10000 && size < 32 || insn & 0xffff_fc00 == 0x6eb0_3800 => {
            lanes(&a, size).iter().map(|x| x.zext(size * 2)).reduce(|x, y| x.add(&y))?
        }
        _ => return None,
    };
    st.vectors[rd] = r.zext(128);
    Some(())
}
