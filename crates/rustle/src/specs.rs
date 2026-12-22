//! What each subject should compute. One spec covers every architecture.
//!
//! These are trusted, so they say what the answer is in the plainest way, such as
//! by adding in more bits, rather than how the code finds it.

use crate::arch::memory::{join, original_byte};
use crate::expr::{Bin, E, Env, applied};
use std::ops::Index;
use std::rc::Rc;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Param {
    /// An integer of 32 or 64 bits. Narrower ones have ABI rules that aren't modelled.
    Int(u32),
    /// `&T` or `&mut T`, where `T` is an integer of this many bytes.
    Ref { bytes: u32, mutable: bool },
    /// `&[T]` or `&mut [T]`, which takes two registers.
    Slice { bytes: u32, mutable: bool },
}

/// A value that is defined one element at a time. Its loop goes around `Call::count` times.
pub struct Fold {
    pub width: u32,
    /// The value before the first element.
    pub start: fn(&Call) -> E,
    /// The value after element `i`, from the one before it.
    pub step: fn(&Call, i: &E, before: &E) -> E,
    /// When later elements no longer change the value, which lets a loop end early. This is
    /// not trusted: that `step` keeps such a value is proved.
    pub settled: Option<fn(&Call, &E) -> E>,
}

/// What is true in the end, for each two positions in the one slice that is passed.
pub struct Property {
    /// Whether the slice has to be sorted when the call starts.
    pub needs_sorted: bool,
    /// Whether the elements may only change places.
    pub permutes: bool,
    /// Has to hold for every `p` and `q`, also those outside of the slice.
    pub holds: fn(&Call, &End, p: &E, q: &E) -> E,
}

/// How a call ends: what it returns, and what each position in the slice has then.
pub struct End<'a> {
    pub result: E,
    pub at: &'a dyn Fn(&E) -> E,
}

pub struct Spec {
    pub name: &'static str,
    pub params: &'static [Param],
    /// The width of the result, or 0 if there is none.
    pub ret: u32,
    pub result: fn(&Call) -> E,
    pub fold: Option<Fold>,
    /// What element `i` of a mutable parameter holds in the end. What it held at first is
    /// `Call::at`.
    pub writes: Option<fn(&Call, param: usize, i: &E) -> E>,
    /// Says more than `result` and `writes` can, and instead of them.
    pub property: Option<Property>,
    /// Whether `rustc` makes SIMD code of it at O3.
    pub vectorized: bool,
}

const PLAIN: Spec =
    Spec { name: "", params: &[], ret: 0, result: |_| E::konst(0, 1), fold: None, writes: None, property: None, vectorized: false };

const I32: Param = Param::Int(32);
const I64: Param = Param::Int(64);
const fn slice(bytes: u32) -> Param {
    Param::Slice { bytes, mutable: false }
}
const fn slice_mut(bytes: u32) -> Param {
    Param::Slice { bytes, mutable: true }
}
const REF_MUT: Param = Param::Ref { bytes: 8, mutable: true };

const SUM: Fold =
    Fold { width: 32, start: |_| E::konst(0, 32), step: |a, i, total| total.add(&a.at(0, i)), settled: None };
/// FNV's start.
const HASH_START: u128 = 0xcbf2_9ce4_8422_2325;
const HASH: Fold = Fold {
    width: 64,
    start: |_| E::konst(HASH_START, 64),
    step: |a, i, h| h.ror(59).xor(&a.at(0, i).zext(64)),
    settled: None,
};
/// The length means that it isn't found yet.
const POSITION: Fold = Fold {
    width: 64,
    start: |a| a.len(0),
    step: |a, i, found| found.eq(&a.len(0)).and(&a.at(0, i).eq(&a[1])).ite(i, found),
    settled: Some(|a, found| found.eq(&a.len(0)).not()),
};
const HASH_ENUMERATE: Fold = Fold {
    width: 64,
    start: |_| E::konst(0, 64),
    step: |a, i, h| h.ror(57).xor(&a.at(0, i).zext(64).add(i)),
    settled: None,
};
const HASH_CALLS: Fold = Fold {
    width: 64,
    start: |_| E::konst(HASH_START, 64),
    step: |a, i, h| h.xor(&a.at(0, i).zext(64)).bin(Bin::Mul, &E::konst(0x0100_0000_01b3, 64)),
    settled: None,
};

/// The result is what is left after going through the first slice.
const fn folds(name: &'static str, params: &'static [Param], ret: u32, fold: Fold) -> Spec {
    Spec { name, params, ret, result: Call::folded, fold: Some(fold), ..PLAIN }
}

const LOWER_BOUND: Property = Property {
    needs_sorted: true,
    permutes: false,
    holds: |a, end, p, _| {
        let (found, len) = (&end.result, &a.len(0));
        let is_less = (end.at)(p).ult(&a[1]);
        let right = p.ult(len).implies(&p.ult(found).eq(&is_less));
        len.ult(found).not().and(&right)
    },
};
const BINARY_SEARCH: Property = Property {
    needs_sorted: true,
    permutes: false,
    holds: |a, end, p, _| {
        let (found, len) = (&end.result, &a.len(0));
        let is_equal = (end.at)(p).eq(&a[1]);
        let right = found.ult(len).ite(&p.eq(found).implies(&is_equal), &p.ult(len).implies(&is_equal.not()));
        len.ult(found).not().and(&right)
    },
};
const SORT: Property = Property {
    needs_sorted: false,
    permutes: true,
    holds: |a, end, p, q| {
        let in_order = (end.at)(q).ult(&(end.at)(p)).not();
        p.ult(q).and(&q.ult(&a.len(0))).implies(&in_order)
    },
};

const fn searches(name: &'static str, property: Property) -> Spec {
    Spec { name, params: const { &[slice(4), I32] }, ret: 64, property: Some(property), ..PLAIN }
}
const fn sorts(name: &'static str) -> Spec {
    Spec { name, params: const { &[slice_mut(4)] }, property: Some(SORT), ..PLAIN }
}

pub const SPECS: &[Spec] = &[
    Spec { name: "max_i32", params: &[I32, I32], ret: 32, result: |a| a[0].slt(&a[1]).ite(&a[1], &a[0]), ..PLAIN },
    Spec { name: "max_u64", params: &[I64, I64], ret: 64, result: |a| a[0].ult(&a[1]).ite(&a[1], &a[0]), ..PLAIN },
    Spec { name: "sat_add_u32", params: &[I32, I32], ret: 32, result: saturating_add_unsigned, ..PLAIN },
    Spec { name: "sat_add_u64", params: &[I64, I64], ret: 64, result: saturating_add_unsigned, ..PLAIN },
    Spec { name: "sat_add_i32", params: &[I32, I32], ret: 32, result: saturating_add_signed, ..PLAIN },
    Spec { name: "abs_i32", params: &[I32], ret: 32, result: wrapping_abs, ..PLAIN },
    Spec { name: "abs_i64", params: &[I64], ret: 64, result: wrapping_abs, ..PLAIN },
    Spec { name: "median_i32", params: &[I32, I32, I32], ret: 32, result: median, ..PLAIN },
    Spec { name: "swap_halves", params: &[I64], ret: 64, result: |a| a[0].ror(32), ..PLAIN },
    Spec {
        name: "get_or",
        params: &[slice(4), I64, I32],
        ret: 32,
        result: |a| a[1].ult(&a.len(0)).ite(&a.at(0, &a[1]), &a[2]),
        ..PLAIN
    },
    Spec {
        name: "swap_refs",
        params: &[REF_MUT, REF_MUT],
        writes: Some(|a, param, i| a.at(1 - param, i)),
        ..PLAIN
    },
    Spec {
        name: "swap_at",
        params: &[slice_mut(4), I64, I64],
        ret: 32,
        result: |a| both_inside(a).zext(32),
        writes: Some(|a, _, i| {
            let swapped = i.eq(&a[1]).ite(&a.at(0, &a[2]), &i.eq(&a[2]).ite(&a.at(0, &a[1]), &a.at(0, i)));
            both_inside(a).ite(&swapped, &a.at(0, i))
        }),
        ..PLAIN
    },
    Spec {
        name: "sum",
        params: &[slice(4)],
        ret: 32,
        result: Call::folded,
        fold: Some(SUM),
        vectorized: true,
        ..PLAIN
    },
    Spec {
        name: "hash",
        params: &[slice(1)],
        ret: 64,
        result: Call::folded,
        fold: Some(HASH),
        ..PLAIN
    },
    Spec {
        name: "position",
        params: &[slice(4), I32],
        ret: 64,
        result: Call::folded,
        fold: Some(POSITION),
        ..PLAIN
    },
    Spec {
        name: "add_to_all",
        params: &[slice_mut(4), I32],
        writes: Some(|a, _, i| a.at(0, i).add(&a[1])),
        vectorized: true,
        ..PLAIN
    },
    Spec { name: "max_of_three", params: &[I32, I32, I32], ret: 32, result: max_of_three, ..PLAIN },
    Spec { vectorized: true, ..folds("sum_for", &[slice(4)], 32, SUM) },
    Spec { vectorized: true, ..folds("sum_fold", &[slice(4)], 32, SUM) },
    folds("hash_range", &[slice(1)], 64, HASH),
    folds("hash_enumerate", &[slice(4)], 64, HASH_ENUMERATE),
    folds("position_iter", &[slice(4), I32], 64, POSITION),
    Spec {
        name: "add_iter_mut",
        params: &[slice_mut(4), I32],
        writes: Some(|a, _, i| a.at(0, i).add(&a[1])),
        vectorized: true,
        ..PLAIN
    },
    folds("hash_calls", &[slice(4)], 64, HASH_CALLS),
    searches("lower_bound", LOWER_BOUND),
    searches("partition_point", LOWER_BOUND),
    searches("binary_search", BINARY_SEARCH),
    sorts("insertion_sort"),
    sorts("insertion_sort_shift"),
    sorts("selection_sort"),
    sorts("bubble_sort"),
    sorts("heapsort"),
    sorts("quicksort"),
];

/// The arguments of a call, and the memory that they point to when it starts.
#[derive(Clone)]
pub struct Call {
    params: &'static [Param],
    /// The integer, or the address.
    values: Vec<E>,
    /// How many elements a reference or slice has. Zero for an integer.
    lens: Vec<E>,
    fold: Option<&'static Fold>,
    /// What memory holds, in a call with known arguments.
    known: Option<Rc<Env>>,
}

impl Index<usize> for Call {
    type Output = E;
    fn index(&self, param: usize) -> &E {
        &self.values[param]
    }
}

impl Param {
    pub fn bytes(self) -> u32 {
        match self {
            Param::Int(_) => 1,
            Param::Ref { bytes, .. } | Param::Slice { bytes, .. } => bytes,
        }
    }
    pub fn is_mutable(self) -> bool {
        matches!(self, Param::Ref { mutable: true, .. } | Param::Slice { mutable: true, .. })
    }
}

/// Names of the variables that stand for the arguments, and the one for a loop's progress.
pub fn value_name(param: usize) -> String {
    format!("arg{param}")
}
pub fn len_name(param: usize) -> String {
    format!("len{param}")
}
pub const FOLD: &str = "fold";

impl Call {
    /// Any call at all.
    pub fn unknown(spec: &'static Spec) -> Call {
        let width = |p: &Param| if let Param::Int(w) = p { *w } else { 64 };
        let values = spec.params.iter().enumerate().map(|(i, p)| E::var(value_name(i), width(p)));
        let lens = spec.params.iter().enumerate().map(|(i, p)| match p {
            Param::Int(_) => E::konst(0, 64),
            Param::Ref { .. } => E::konst(1, 64),
            Param::Slice { .. } => E::var(len_name(i), 64),
        });
        Call {
            params: spec.params,
            values: values.collect(),
            lens: lens.collect(),
            fold: spec.fold.as_ref(),
            known: None,
        }
    }

    /// The same call where some things are known.
    pub fn assign(&self, env: &Rc<Env>) -> Call {
        Call {
            params: self.params,
            values: self.values.iter().map(|e| e.assign(env)).collect(),
            lens: self.lens.iter().map(|e| e.assign(env)).collect(),
            fold: self.fold,
            known: Some(env.clone()),
        }
    }

    /// The same call, but on the slice of `len` elements at `start` as its first argument.
    pub fn with_first(&self, start: &E, len: &E) -> Call {
        let mut call = self.clone();
        call.values[0] = start.clone();
        call.lens[0] = len.clone();
        call
    }

    pub fn params(&self) -> impl Iterator<Item = (usize, Param)> {
        self.params.iter().copied().enumerate()
    }
    pub fn pointers(&self) -> impl Iterator<Item = (usize, Param)> {
        self.params().filter(|(_, p)| !matches!(p, Param::Int(_)))
    }
    pub fn len(&self, param: usize) -> E {
        self.lens[param].clone()
    }
    /// The size of what `param` points to, in bytes.
    pub fn size(&self, param: usize) -> E {
        self.offset(param, &self.lens[param])
    }
    /// How far element `i` is from the first.
    pub fn offset(&self, param: usize, i: &E) -> E {
        i.shift(Bin::Shl, self.params[param].bytes().ilog2())
    }
    /// Element `i` of what `param` points to, when the call starts.
    pub fn at(&self, param: usize, i: &E) -> E {
        let start = self.values[param].add(&self.offset(param, i));
        let bytes = (0..self.params[param].bytes()).map(|b| original_byte(&start.add(&E::konst(b as u128, 64))));
        let value = join(bytes);
        self.known.as_ref().map_or(value.clone(), |env| value.assign(env))
    }

    /// How many elements a loop goes through: those of the first slice.
    pub fn count(&self) -> E {
        self.pointers().next().map_or(E::konst(0, 64), |(i, _)| self.len(i))
    }
    /// The fold's value after the first `n` elements.
    pub fn folded_to(&self, n: &E) -> E {
        let fold = self.fold.expect("the spec has a fold");
        if n.as_const() == Some(0) {
            return (fold.start)(self);
        }
        match (n.as_const(), self.count().as_const()) {
            // With a known length there are few enough to write out.
            (Some(n), Some(_)) => (0..n).fold((fold.start)(self), |v, i| {
                (fold.step)(self, &E::konst(i, 64), &v)
            }),
            _ => E::app(FOLD, n, fold.width),
        }
    }
    /// The fold's value after all elements.
    pub fn folded(&self) -> E {
        self.folded_to(&self.count())
    }

    /// What Rust guarantees about references: they are aligned, not null, don't wrap around
    /// and are at most `isize::MAX` bytes, and a mutable one doesn't overlap any other.
    pub fn guarantees(&self) -> E {
        let not_after = |a: &E, b: &E| b.ult(a).not();
        let mut ok = E::bool(true);
        for (i, p) in self.pointers() {
            let (start, size) = (&self.values[i], self.size(i));
            let most = E::konst(i64::MAX as u128 / p.bytes() as u128, 64);
            ok = ok.and(&start.is_zero().not());
            ok = ok.and(&start.and(&E::konst(p.bytes() as u128 - 1, 64)).is_zero());
            ok = ok.and(&not_after(&self.lens[i], &most));
            ok = ok.and(&not_after(start, &E::konst(0, 64).sub(&E::konst(1, 64)).sub(&size)));
            for (j, q) in self.pointers().filter(|(j, _)| *j > i) {
                if p.is_mutable() || q.is_mutable() {
                    let (other, other_size) = (&self.values[j], self.size(j));
                    let apart = not_after(&start.add(&size), other).or(&not_after(&other.add(&other_size), start));
                    ok = ok.and(&apart.or(&size.is_zero()).or(&other_size.is_zero()));
                }
            }
        }
        ok
    }
}

impl Spec {
    /// The byte at `address` after the first `done` elements of each mutable parameter have
    /// their final values, or all if that is `None`.
    pub fn memory(&self, call: &Call, done: Option<&E>, address: &E) -> E {
        let Some(writes) = self.writes else { return original_byte(address) };
        call.pointers().filter(|(_, p)| p.is_mutable()).fold(original_byte(address), |before, (i, p)| {
            let distance = address.sub(&call[i]);
            let changed = distance.ult(&done.map_or(call.size(i), |n| call.offset(i, n)));
            let value = writes(call, i, &distance.shift(Bin::Lshr, p.bytes().ilog2()));
            let which = distance.and(&E::konst(p.bytes() as u128 - 1, 64));
            let byte = (0..p.bytes()).fold(E::konst(0, 8), |other, b| {
                let this = which.eq(&E::konst(b as u128, 64));
                this.ite(&value.bits(b * 8, 8), &other)
            });
            changed.ite(&byte, &before)
        })
    }

    /// Shows a call as Rust would write it. Long slices are cut short.
    pub fn show_call(&self, env: &Env) -> String {
        let get = |name: &str| env.get(name).copied().unwrap_or(0);
        let element = |i: usize, bytes: u32, at: u128| {
            let address = get(&value_name(i)).wrapping_add(at * bytes as u128);
            let byte = |b: u32| get(&applied("mem", (address + b as u128) & u64::MAX as u128)) << (b * 8);
            format!("{:#x}", (0..bytes).fold(0, |v, b| v | byte(b)))
        };
        let args = self.params.iter().enumerate().map(|(i, p)| match p {
            Param::Int(_) => format!("{:#x}", get(&value_name(i))),
            Param::Ref { bytes, .. } => format!("&{}", element(i, *bytes, 0)),
            Param::Slice { bytes, .. } => {
                let len = get(&len_name(i));
                let mut all: Vec<_> = (0..len.min(9)).map(|at| element(i, *bytes, at)).collect();
                if len > 9 {
                    all.push(format!("... {len} in all"));
                }
                format!("&[{}]", all.join(", "))
            }
        });
        format!("{}({})", self.name, args.collect::<Vec<_>>().join(", "))
    }
}

fn both_inside(a: &Call) -> E {
    a[1].ult(&a.len(0)).and(&a[2].ult(&a.len(0)))
}

/// Whichever argument no other is greater than.
fn max_of_three(a: &Call) -> E {
    let le = |x: &E, y: &E| y.slt(x).not();
    let greatest = |x: &E, p: &E, q: &E| le(p, x).and(&le(q, x));
    let (a, b, c) = (&a[0], &a[1], &a[2]);
    greatest(a, b, c).ite(a, &greatest(b, a, c).ite(b, c))
}

/// Whichever argument lies between the other two.
fn median(a: &Call) -> E {
    let le = |x: &E, y: &E| y.slt(x).not();
    let between = |x: &E, p: &E, q: &E| le(p, x).and(&le(x, q)).or(&le(q, x).and(&le(x, p)));
    let (a, b, c) = (&a[0], &a[1], &a[2]);
    between(a, b, c).ite(a, &between(b, a, c).ite(b, c))
}

/// The exact sum, or the largest value if that is smaller.
fn saturating_add_unsigned(a: &Call) -> E {
    let w = a[0].width();
    let sum = a[0].zext(w + 1).add(&a[1].zext(w + 1));
    let max = E::konst((1 << w) - 1, w + 1);
    max.ult(&sum).ite(&max, &sum).low(w)
}

/// The exact sum, brought into the range of the type.
fn saturating_add_signed(a: &Call) -> E {
    let w = a[0].width();
    let sum = a[0].sext(w + 1).add(&a[1].sext(w + 1));
    let max = E::konst((1 << (w - 1)) - 1, w + 1);
    let min = E::konst(1 << (w - 1), w).sext(w + 1);
    max.slt(&sum).ite(&max, &sum.slt(&min).ite(&min, &sum)).low(w)
}

/// `-a` if `a` is negative. The most negative value has no opposite and stays as it is.
fn wrapping_abs(a: &Call) -> E {
    let zero = E::konst(0, a[0].width());
    a[0].slt(&zero).ite(&zero.sub(&a[0]), &a[0])
}
