//! Calls with known arguments and memory, and what the spec says about them.

use crate::expr::{E, Env, applied};
use crate::specs::{Call, End, Param, Spec, len_name, value_name};
use std::rc::Rc;

pub struct Case {
    pub spec: &'static Spec,
    /// The arguments and what they point to, by the names of the variables that stand for them.
    pub env: Rc<Env>,
    pub call: Call,
    /// What the caller puts into the argument registers, in order.
    pub regs: Vec<u64>,
    /// Which parameter points to memory, where, and what is there.
    pub memory: Vec<(usize, u64, Vec<u8>)>,
}

impl Case {
    /// A call with random contents, where the first slice has `len` elements. `integer` gives
    /// integers. If `echo`, they are elements of the slice before them instead. `place`
    /// gives an aligned address for a parameter that takes so many bytes.
    pub fn new(
        spec: &'static Spec,
        len: u64,
        echo: bool,
        random: &mut dyn FnMut() -> u64,
        integer: &mut dyn FnMut() -> u64,
        place: &mut dyn FnMut(usize, usize) -> u64,
    ) -> Case {
        let (mut env, mut regs, mut memory) = (Env::new(), vec![], vec![]);
        let mut element = None;
        for (i, &param) in spec.params.iter().enumerate() {
            let bytes = param.bytes() as usize;
            if let Param::Int(width) = param {
                let value = element.filter(|_| echo).unwrap_or_else(&mut *integer);
                regs.push(value);
                env.insert(value_name(i), E::konst(value as u128, width).as_const().unwrap());
                continue;
            }
            let len = if let Param::Slice { .. } = param { len + 3 * i as u64 } else { 1 };
            let mut contents: Vec<u8> = (0..len as usize * bytes).map(|_| random() as u8).collect();
            if spec.property.as_ref().is_some_and(|property| property.needs_sorted) {
                sort(&mut contents, bytes);
            }
            if len > 0 {
                let at = (random() % len) as usize * bytes;
                element = Some(contents[at..at + bytes].iter().rev().fold(0, |v, b| v << 8 | *b as u64));
            }
            let start = place(i, contents.len());
            regs.push(start);
            env.insert(value_name(i), start as u128);
            if let Param::Slice { .. } = param {
                regs.push(len);
                env.insert(len_name(i), len as u128);
            }
            for (at, byte) in contents.iter().enumerate() {
                env.insert(applied("mem", start as u128 + at as u128), *byte as u128);
            }
            memory.push((i, start, contents));
        }
        let env = Rc::new(env);
        let call = Call::unknown(spec).assign(&env);
        Case { spec, env, call, regs, memory }
    }

    /// Whether it is right to return `result` and to leave `after` in memory, which is in the
    /// order of `memory`.
    pub fn accepts(&self, result: u64, after: &[Vec<u8>]) -> bool {
        let Some(property) = &self.spec.property else {
            return (self.spec.ret == 0 || result == self.result()) && after == self.memory_after();
        };
        let (_, _, before) = &self.memory[0];
        let (mut sorted_before, mut sorted_after) = (before.clone(), after[0].clone());
        sort(&mut sorted_before, 4);
        sort(&mut sorted_after, 4);
        let same = if property.permutes { sorted_before == sorted_after } else { *before == after[0] };
        let number = |i: u128| after[0][i as usize * 4..][..4].iter().rev().fold(0, |v, b| v << 8 | *b as u128);
        let len = before.len() as u128 / 4;
        // What the property says about positions outside of the slice may not depend on this.
        let at = |p: &E| E::konst(p.as_const().filter(|p| *p < len).map_or(0, number), 32);
        let end = End { result: E::konst(result as u128, 64), at: &at };
        let position = |i: u128| E::konst(i, 64);
        let holds = |p, q| (property.holds)(&self.call, &end, &position(p), &position(q)).as_const() == Some(1);
        same && (0..=len).all(|p| (0..=len).all(|q| holds(p, q)))
    }

    /// The right result, which is 0 if there is none.
    pub fn result(&self) -> u64 {
        let result = (self.spec.result)(&self.call).eval(&self.env);
        result.expect("everything is known") as u64
    }

    /// The right contents in the end of what each parameter points to, as in `memory`.
    pub fn memory_after(&self) -> Vec<Vec<u8>> {
        let byte = |address: u64| {
            let byte = self.spec.memory(&self.call, None, &E::konst(address as u128, 64));
            byte.eval(&self.env).expect("everything is known") as u8
        };
        let after = |(_, start, before): &(usize, u64, Vec<u8>)| {
            (0..before.len() as u64).map(|i| byte(start + i)).collect()
        };
        self.memory.iter().map(after).collect()
    }
}

/// Sorts numbers of so many bytes.
fn sort(contents: &mut [u8], bytes: usize) {
    let mut all: Vec<Vec<u8>> = contents.chunks(bytes).map(|c| c.iter().rev().copied().collect()).collect();
    all.sort();
    let sorted = all.iter().flat_map(|c| c.iter().rev());
    contents.iter_mut().zip(sorted).for_each(|(to, from)| *to = *from);
}
