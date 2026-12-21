//! Proofs about loops, for any number of iterations.
//!
//! Paths are cut where a loop starts again. For each such place this guesses an invariant:
//! what every register and stack slot holds, given only the arguments and `k`, the number of
//! elements that are done. The guesses come from runs on sample inputs, and nothing depends
//! on them being right. What counts is that Z3 proves, for every input and `k`, that
//!
//! 1. each path from the function's start to such a place establishes its invariant,
//! 2. each path from one such place to another keeps it, and gets closer to the end,
//! 3. each path from there to a return gives the right result, and none does wrong.
//!
//! A guess that doesn't survive 1 and 2 is dropped, and what it was about can then be
//! anything. If 3 needed it, there is no proof.

use crate::arch::memory::join;
use crate::arch::{State, lanes};
use crate::cases::Case;
use crate::exec::{End, Halt, Loops, Path};
use crate::expr::{Bin, E, Env};
use crate::property;
use crate::solver::{self, Answer};
use crate::specs::{Call, FOLD, Param};
use crate::verify::{Problem, SECONDS};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

/// The number of elements that are done.
const DONE: &str = "k";
/// How many choices of what `k` could be are tried.
const ATTEMPTS: usize = 3;

/// Somewhere that a value lives across iterations.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Loc {
    Reg(usize),
    Vector(usize),
    /// An offset from the stack pointer at entry, and a size in bytes.
    Stack(i64, u32),
}

impl Loc {
    pub fn width(self) -> u32 {
        match self {
            Loc::Reg(_) => 64,
            Loc::Vector(_) => 128,
            Loc::Stack(_, size) => size * 8,
        }
    }
}

pub fn read(state: &State, loc: Loc) -> Option<E> {
    match loc {
        Loc::Reg(r) => Some(state.regs[r].clone()),
        Loc::Vector(r) => Some(state.vectors[r].clone()),
        Loc::Stack(at, size) => state.peek(at, size),
    }
}

pub fn set(state: &mut State, loc: Loc, value: &E) {
    match loc {
        Loc::Reg(r) => state.regs[r] = value.clone(),
        Loc::Vector(r) => state.vectors[r] = value.clone(),
        Loc::Stack(at, _) => state.poke(at, value),
    }
}

/// `value = base + scale * k + plus`
#[derive(Clone, Copy, Debug)]
struct Linear {
    /// Which of `View::bases`.
    base: usize,
    scale: i64,
    plus: u128,
}

impl Linear {
    fn value(&self, view: &View) -> E {
        let scaled = match self.scale {
            0 => E::konst(0, 64),
            s if s > 0 => view.k.shift(Bin::Shl, s.ilog2()),
            s => E::konst(0, 64).sub(&view.k.shift(Bin::Shl, (-s).ilog2())),
        };
        view.bases[self.base].add(&scaled).add(&E::konst(self.plus, 64))
    }
    /// The `k` for which `value` could be right.
    fn solve(&self, value: &E, bases: &[E]) -> E {
        let scaled = value.sub(&bases[self.base]).sub(&E::konst(self.plus, 64));
        let scaled = if self.scale < 0 { E::konst(0, 64).sub(&scaled) } else { scaled };
        let scaled = scaled.tidy_sum();
        scaled.shift(Bin::Lshr, self.scale.unsigned_abs().ilog2())
    }
}

/// What a location may hold, in terms of the arguments and `k`.
#[derive(Clone, Debug)]
enum Guess {
    /// What it held when the loop was first reached.
    Same(E),
    /// The spec's fold so far. The upper half may be zero, copies of the sign, or anything.
    Fold(Upper),
    /// Element `k`, or the one before.
    Element { which: usize },
    Linear(Linear),
}

#[derive(Clone, Copy, Debug)]
enum Upper {
    Zero,
    Sign,
    Garbage,
}

/// The things that guesses are made of, either symbolic or in one sample.
struct View {
    k: E,
    bases: Vec<E>,
    fold: Option<E>,
    elements: Vec<E>,
}

/// Values that addresses and counters start from, or end at.
fn bases(call: &Call) -> Vec<E> {
    let count = call.count();
    // Unrolled loops do a multiple of 2, 4, 8 or 16 elements, and then the rest.
    let parts = [1u64, 3, 7, 15].map(|m| (count.and(&E::konst(!m as u128, 64)), count.and(&E::konst(m as u128, 64))));
    let mut all = vec![E::konst(0, 64), count.clone()];
    all.extend(parts.iter().flat_map(|(whole, rest)| [whole.clone(), rest.clone()]));
    // The loop for the rest may count from zero again.
    all.extend(parts.iter().map(|(whole, _)| E::konst(0, 64).sub(whole)));
    for (i, p) in call.params() {
        match p {
            Param::Int(_) => all.push(call[i].zext(64)),
            _ => {
                all.extend([call[i].clone(), call[i].add(&call.size(i)), call.len(i), call.size(i)]);
                all.extend(parts.iter().map(|(whole, _)| call[i].add(&call.offset(i, whole))));
                all.extend(parts.iter().map(|(_, rest)| call.offset(i, rest)));
            }
        }
    }
    all
}

impl View {
    fn new(call: &Call, k: &E, fold: Option<E>) -> View {
        let before = k.sub(&E::konst(1, 64));
        let elements = call.pointers().flat_map(|(i, _)| [call.at(i, k), call.at(i, &before)]);
        View { k: k.clone(), bases: bases(call), fold, elements: elements.collect() }
    }
}

impl Guess {
    /// `garbage` names bits that can be anything.
    fn value(&self, view: &View, w: u32, garbage: &str) -> E {
        let fit = |e: &E| if e.width() >= w { e.low(w) } else { e.zext(w) };
        match self {
            Guess::Same(e) => e.clone(),
            Guess::Element { which } => fit(&view.elements[*which]),
            Guess::Linear(l) => fit(&l.value(view)),
            Guess::Fold(upper) => {
                let fold = view.fold.as_ref().expect("there is a fold");
                match upper {
                    _ if fold.width() >= w => fit(fold),
                    Upper::Zero => fit(fold),
                    Upper::Sign => fold.sext(w),
                    Upper::Garbage => E::var(garbage, w - fold.width()).concat(fold),
                }
            }
        }
    }
    /// Whether that is what a sample has.
    fn fits(&self, view: &View, env: &Env, found: &E) -> bool {
        match self {
            Guess::Same(e) => e.assign(env).same(found),
            Guess::Fold(Upper::Garbage) => {
                let fold = view.fold.as_ref().unwrap();
                found.width() > fold.width() && found.low(fold.width()).same(fold)
            }
            _ => {
                let value = self.value(view, found.width(), "");
                value.as_const().is_some() && value.as_const() == found.as_const()
            }
        }
    }
}

/// Things that may be true of `k`.
fn facts(p: &Problem, call: &Call, view: &View) -> Vec<E> {
    let k = &view.k;
    let count = call.count();
    let masks = [1u64, 3, 7, 15];
    let mut bounds = vec![count.clone()];
    bounds.extend(masks.iter().map(|m| count.and(&E::konst(!m as u128, 64))));
    // Some unrolled loops start with the elements that don't fill an iteration.
    bounds.extend(masks.iter().skip(1).map(|m| count.and(&E::konst(*m as u128, 64))));
    let mut all = vec![];
    for b in &bounds {
        all.extend([b.ult(k).not(), k.ult(b), k.ult(b).not()]);
    }
    all.extend(masks.iter().map(|m| k.and(&E::konst(*m as u128, 64)).is_zero()));
    all.extend(masks.iter().skip(1).map(|m| count.sub(k).and(&E::konst(*m as u128, 64)).is_zero()));
    if let (Some(fold), Some(spec)) = (&view.fold, &p.spec.fold) {
        all.push(fold.eq(&(spec.start)(call)));
    }
    all
}

/// A run on known arguments.
struct Sample {
    env: Rc<Env>,
    call: Call,
    /// The fold after 0, 1, ... elements.
    folds: Vec<E>,
    /// Each time that it got to a place where paths are cut.
    arrivals: Vec<(u64, State)>,
}

pub fn random(seed: &mut u64) -> u64 {
    *seed = seed.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let z = (*seed ^ (*seed >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    let z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

fn samples(p: &Problem, cuts: &BTreeSet<u64>) -> Result<Vec<Sample>, String> {
    let mut seed = 1;
    let mut all = vec![];
    // Enough elements to go around an unrolled loop a few times, and to leave each remainder.
    for (n, len) in [37u64, 1, 2, 3, 6, 8, 16, 28, 37, 13].into_iter().enumerate() {
        // In the last samples, integers are also found in the slice.
        let mut state = seed;
        let mut next = || random(&mut state);
        let mut numbers = seed ^ 1 << 40;
        let mut place = |i: usize, _| ((i as u64 + 1) << 33) + n as u64 * 8 * 37;
        let case = Case::new(p.spec, len, n >= 8, &mut next, &mut || random(&mut numbers), &mut place);
        seed = state ^ numbers;
        let env = case.env;
        let mut known = p.assign(&env);
        known.entry.sample = Some(Rc::new(known.entry.with_some_stack(&env)));
        let mut arrivals = vec![];
        let mut first = true;
        let mut observe = |pc, state: &State| {
            // The function's start may be such a place, but it isn't an arrival.
            if cuts.contains(&pc) && !std::mem::take(&mut first) {
                arrivals.push((pc, state.clone()));
            }
            first = false;
        };
        let paths = known.run((0, known.entry.clone()), Loops::Known(&mut observe));
        match paths {
            Err(Halt::Garbage) => return Err("a loop depends on garbage".into()),
            Err(_) => return Err("a loop does not seem to end".into()),
            Ok(_) => {}
        }
        let mut folds = vec![];
        if let Some(fold) = &p.spec.fold {
            let count = known.call.count().as_const().unwrap();
            folds.push((fold.start)(&known.call));
            for i in 0..count {
                folds.push((fold.step)(&known.call, &E::konst(i, 64), &folds[i as usize]));
            }
        }
        all.push(Sample { env, call: known.call, folds, arrivals });
    }
    Ok(all)
}

/// A place where paths are cut, with its invariant.
struct Head {
    pc: u64,
    /// The position in the order in which they were found.
    order: usize,
    /// Where to read `k` off.
    counter: (Loc, Linear),
    /// Guesses for each location, best first. Only the first is part of the invariant.
    guesses: BTreeMap<Loc, Vec<E>>,
    /// Vector registers whose lanes, all added up, are the fold so far. SIMD code has a part
    /// of a sum in each.
    parts: Vec<usize>,
    facts: Vec<E>,
    /// The most elements that one iteration does in the samples.
    stride: u64,
}

impl Head {
    /// Guesses an invariant for `pc`, which some path from outside reaches in state `first`.
    fn guess(p: &Problem, samples: &[Sample], pc: u64, first: &State, order: usize, attempt: usize) -> Option<Head> {
        let here: Vec<(usize, &State)> = samples
            .iter()
            .enumerate()
            .flat_map(|(s, sample)| sample.arrivals.iter().filter(|a| a.0 == pc).map(move |a| (s, &a.1)))
            .collect();
        let (_, some) = here.first()?;
        let mut locs: Vec<Loc> = (0..some.regs.len()).map(Loc::Reg).collect();
        locs.extend((0..some.vectors.len()).map(Loc::Vector));
        locs.extend(some.stack_values().into_iter().map(|(at, size)| Loc::Stack(at, size)));
        // What each location holds in every arrival, if they all have it.
        let held: Vec<(Loc, Vec<E>)> = locs
            .into_iter()
            .filter_map(|loc| Some((loc, here.iter().map(|(_, st)| read(st, loc)).collect::<Option<_>>()?)))
            .collect();

        let (counter, done) = Head::counters(p, samples, &here, &held).into_iter().nth(attempt)?;
        let views: Vec<View> = here.iter().zip(&done).map(|((s, _), k)| samples[*s].view(*k)).collect();
        let k = E::var(DONE, 64);
        let fold = p.spec.fold.as_ref().map(|f| E::app(FOLD, &k, f.width));
        let symbolic = View::new(&p.call, &k, fold);

        let mut guesses = BTreeMap::new();
        for (loc, values) in &held {
            let w = values[0].width();
            let fits = |g: &Guess| {
                here.iter().zip(&views).zip(values).all(|(((s, _), view), v)| g.fits(view, &samples[*s].env, v))
            };
            let mut options = vec![];
            // Only names from the function's start still mean the same later on.
            if let Some(e) = read(first, *loc).filter(|e| !e.mentions(|n| n == DONE || n.starts_with('h'))) {
                options.push(Guess::Same(e));
            }
            if p.spec.fold.is_some() {
                options.extend([Upper::Zero, Upper::Sign, Upper::Garbage].map(Guess::Fold));
            }
            options.extend((0..symbolic.elements.len()).map(|which| Guess::Element { which }));
            if w <= 64 {
                options.extend(Head::lines(&views[0], &values[0]).into_iter().map(Guess::Linear));
            }
            let garbage = format!("h{pc:x}_upper{}", guesses.len());
            let good: Vec<E> = options.iter().filter(|g| fits(g)).map(|g| g.value(&symbolic, w, &garbage)).collect();
            guesses.insert(*loc, good);
        }

        let whole = held.iter().any(|(loc, values)| {
            let fold = |s: usize, k: u64| &samples[s].folds[k as usize];
            p.spec.fold.as_ref().is_some_and(|f| {
                let has_it = |((s, _), (k, v)): (&(usize, &State), (&u64, &E))| v.low(f.width).same(fold(*s, *k));
                !matches!(loc, Loc::Vector(_))
                    && values[0].width() >= f.width
                    && here.iter().zip(done.iter().zip(values)).all(has_it)
            })
        });
        let parts = if whole { None } else { Head::parts(p, samples, &here, &done) }.unwrap_or_default();
        for r in &parts {
            guesses.remove(&Loc::Vector(*r));
        }

        let mut true_facts = facts(p, &p.call, &symbolic);
        let seen: Vec<Vec<E>> =
            here.iter().zip(&views).map(|((s, _), v)| facts(p, &samples[*s].call, v)).collect();
        let mut i = 0;
        true_facts.retain(|_| {
            i += 1;
            seen.iter().all(|f| f[i - 1].as_const() == Some(1))
        });
        let strides = here.windows(2).zip(done.windows(2)).filter(|(h, _)| h[0].0 == h[1].0);
        let stride = strides.map(|(_, k)| k[1] - k[0]).max().unwrap_or(1);
        Some(Head { pc, order, counter, guesses, parts, facts: true_facts, stride })
    }

    /// The fewest vector registers whose lanes add up to the fold at each arrival.
    fn parts(p: &Problem, samples: &[Sample], here: &[(usize, &State)], done: &[u64]) -> Option<Vec<usize>> {
        let w = p.spec.fold.as_ref()?.width;
        // The sum of each register's lanes at each arrival, if it is always known.
        let sum = |v: &E| lanes(v, w).into_iter().reduce(|a, b| a.add(&b))?.as_const();
        let sums = |r: usize| here.iter().map(|(_, st)| sum(&st.vectors[r])).collect::<Option<Vec<u128>>>();
        let known: Vec<(usize, Vec<u128>)> =
            (0..here[0].1.vectors.len()).filter_map(|r| Some((r, sums(r)?))).take(10).collect();
        let want: Vec<E> = here.iter().zip(done).map(|((s, _), k)| samples[*s].folds[*k as usize].clone()).collect();
        let adds_up = |set: &u32| {
            want.iter().enumerate().all(|(i, want)| {
                let chosen = known.iter().enumerate().filter(|(n, _)| set >> n & 1 == 1);
                let total = chosen.fold(0u128, |all, (_, (_, sums))| all.wrapping_add(sums[i]));
                E::konst(total, w).as_const() == want.as_const()
            })
        };
        let set = (1..1u32 << known.len()).filter(adds_up).min_by_key(|set| set.count_ones())?;
        Some(known.iter().enumerate().filter(|(n, _)| set >> n & 1 == 1).map(|(_, (r, _))| *r).collect())
    }

    /// Ways in which `value` depends on `k`, going by one sample.
    fn lines(view: &View, value: &E) -> Vec<Linear> {
        let Some(value) = value.as_const() else { return vec![] };
        let mask = if value >> 32 == 0 { u32::MAX as u128 } else { u64::MAX as u128 };
        let mut all = vec![];
        for scale in [0, 1, -1, 2, -2, 4, -4, 8, -8] {
            for base in 0..view.bases.len() {
                let line = Linear { base, scale, plus: 0 };
                let rest = E::konst(value, 64).sub(&line.value(view)).as_const().unwrap() & mask;
                let small = |r: u128| r <= 64 || mask - r < 64;
                // Any constant can stand alone.
                if small(rest) || base == 0 && scale == 0 {
                    let plus = if mask - rest < 64 { rest | !mask & u64::MAX as u128 } else { rest };
                    all.push(Linear { plus, ..line });
                }
            }
        }
        all
    }

    /// Locations that count the finished elements, with the count at each arrival, best first.
    fn counters(
        p: &Problem,
        samples: &[Sample],
        here: &[(usize, &State)],
        held: &[(Loc, Vec<E>)],
    ) -> Vec<((Loc, Linear), Vec<u64>)> {
        let bases: Vec<Vec<E>> = samples.iter().map(|s| bases(&s.call)).collect();
        let counts: Vec<u128> = samples.iter().map(|s| s.call.count().as_const().unwrap()).collect();
        let mut found: Vec<((Loc, Linear), Vec<u64>)> = vec![];
        for (loc, values) in held.iter().filter(|(_, v)| v[0].width() == 64) {
            for base in 0..bases[0].len() {
                for scale in [1i64, -1, 2, -2, 4, -4, 8, -8] {
                    for plus in [0, scale, -scale] {
                        let line = Linear { base, scale, plus: plus as u64 as u128 };
                        let ks: Option<Vec<u64>> = here
                            .iter()
                            .zip(values)
                            .map(|((s, _), v)| {
                                v.as_const()?;
                                let k = line.solve(v, &bases[*s]).as_const()?;
                                let back = (k as u64).wrapping_mul(scale as u64);
                                let back = bases[*s][base].add(&E::konst(back as u128 + line.plus, 64));
                                (k <= counts[*s] && back.as_const() == v.as_const()).then_some(k as u64)
                            })
                            .collect();
                        let Some(ks) = ks else { continue };
                        let steps = || here.windows(2).zip(ks.windows(2)).filter(|(h, _)| h[0].0 == h[1].0);
                        let counts_up = steps().all(|(_, k)| k[0] < k[1]) && steps().next().is_some();
                        if counts_up && found.iter().all(|(_, other)| *other != ks) {
                            found.push(((*loc, line), ks));
                        }
                    }
                }
            }
        }
        // The best one explains the most: what is accumulated, or how far memory is done.
        let score = |ks: &[u64]| {
            let views = || here.iter().zip(ks).map(|((s, _), k)| (&samples[*s], *k));
            let mut score = 0;
            if let Some(fold) = &p.spec.fold {
                let low = |v: &E| v.low(fold.width.min(v.width()));
                score += held
                    .iter()
                    .filter(|(_, vs)| {
                        vs[0].width() >= fold.width
                            && vs.iter().zip(views()).all(|(v, (s, k))| low(v).same(&s.folds[k as usize]))
                    })
                    .count();
                score += Head::parts(p, samples, here, ks).is_some() as usize;
                score += views().all(|(s, k)| s.folds[k as usize].same(&s.folds[0])) as usize;
            }
            if p.writes_memory() {
                score += here.iter().zip(ks).step_by(7).all(|((s, state), k)| samples[*s].memory_fits(p, state, *k))
                    as usize;
            }
            score
        };
        let mut scored: Vec<_> = found.into_iter().map(|f| (score(&f.1), f)).filter(|(n, _)| *n > 0).collect();
        // Of those that explain as much, the ones that don't need a division are easier.
        scored.sort_by_key(|(n, ((_, line), _))| (std::cmp::Reverse(*n), line.scale.abs()));
        scored.into_iter().map(|(_, f)| f).collect()
    }

    /// Any state that the invariant allows, with `k` elements done.
    fn state(&self, p: &Problem) -> State {
        let mut st = p.entry.forgotten(&format!("h{:x}", self.pc));
        for (loc, guesses) in &self.guesses {
            if let Some(value) = guesses.first() {
                set(&mut st, *loc, value);
            }
        }
        if let Some(fold) = &p.spec.fold
            && !self.parts.is_empty()
        {
            // All lanes can be anything, except for one, which is what is left of the fold.
            let name = |r, i| format!("h{:x}_lane{r}_{i}", self.pc);
            let count = 128 / fold.width;
            let mut left = E::app(FOLD, &E::var(DONE, 64), fold.width);
            let mut all: Vec<Vec<E>> =
                self.parts.iter().map(|r| (0..count).map(|i| E::var(name(r, i), fold.width)).collect()).collect();
            for lane in all.iter().flatten().skip(1) {
                left = left.sub(lane);
            }
            all[0][0] = left;
            for (r, lanes) in self.parts.iter().zip(all) {
                st.vectors[*r] = join(lanes);
            }
        }
        if p.writes_memory() {
            let (spec, call) = (p.spec, Call::unknown(p.spec));
            st.lent.start = Some(Rc::new(move |at| spec.memory(&call, Some(&E::var(DONE, 64)), at)));
        }
        st
    }

    /// `k` on arrival in `state`.
    fn done(&self, p: &Problem, state: &State) -> Result<E, String> {
        let counter = read(state, self.counter.0).ok_or("nothing counts the iterations")?;
        Ok(self.counter.1.solve(&counter, &bases(&p.call)))
    }

    /// Everything that the invariant says about `state`, on arrival.
    fn claims(&self, p: &Problem, state: &State) -> Result<Vec<(Claim, E)>, String> {
        let done = self.done(p, state)?;
        let mut claims = vec![];
        for (loc, guesses) in &self.guesses {
            let Some(guess) = guesses.first() else { continue };
            let guess = guess.replace(DONE, &done);
            let holds = read(state, *loc).map_or(E::bool(false), |v| holds_for_some_garbage(&v, &guess));
            claims.push((Claim::Holds(*loc), holds));
        }
        if let Some(fold) = &p.spec.fold
            && !self.parts.is_empty()
        {
            let all = self.parts.iter().flat_map(|r| lanes(&state.vectors[*r], fold.width));
            let sum = all.reduce(|a, b| a.add(&b)).expect("there are lanes");
            claims.push((Claim::Parts, sum.equals(&p.call.folded_to(&done))));
        }
        let facts = self.facts.iter().enumerate();
        claims.extend(facts.map(|(i, fact)| (Claim::Fact(i), fact.replace(DONE, &done))));
        claims.extend(p.memory_goals(state, Some(&done)).into_iter().map(|holds| (Claim::Memory, holds)));
        Ok(claims)
    }
}

impl Sample {
    fn view(&self, k: u64) -> View {
        View::new(&self.call, &E::konst(k as u128, 64), self.folds.get(k as usize).cloned())
    }
    fn memory_fits(&self, p: &Problem, state: &State, k: u64) -> bool {
        let k = E::konst(k as u128, 64);
        self.call.pointers().filter(|(_, p)| p.is_mutable()).all(|(i, _)| {
            (0..self.call.size(i).as_const().unwrap()).all(|b| {
                let at = self.call[i].add(&E::konst(b, 64));
                let (is, want) = (state.lent.byte(&at), p.spec.memory(&self.call, Some(&k), &at));
                is.assign(&self.env).same(&want.assign(&self.env))
            })
        })
    }
}

/// One thing that has to hold on arrival at a head.
enum Claim {
    Holds(Loc),
    Fact(usize),
    Memory,
    Parts,
}

/// What defines the fold, written out for the elements after `k`, since Z3 can't do induction.
pub fn fold_rules(p: &Problem, k: &E, stride: u64) -> E {
    let Some(fold) = &p.spec.fold else { return E::bool(true) };
    let count = p.call.count();
    let value = |n: &E| E::app(FOLD, n, fold.width);
    let mut rules = value(&E::konst(0, 64)).eq(&(fold.start)(&p.call));
    // `after` is the value after `n` elements, written out from the one after `k`.
    let (mut n, mut after) = (k.clone(), value(k));
    for _ in 0..=stride {
        let reached = count.ult(&n).not();
        rules = rules.and(&reached.implies(&value(&n).eq(&after)));
        if let Some(settled) = fold.settled {
            let settled = reached.and(&settled(&p.call, &after));
            rules = rules.and(&settled.implies(&value(&count).eq(&after)));
        }
        after = (fold.step)(&p.call, &n, &after).tidy_sum();
        n = n.add(&E::konst(1, 64));
    }
    let reached = count.ult(&n).not();
    rules = rules.and(&reached.implies(&value(&n).eq(&after)));
    rules
}

/// Proves that `Fold::settled` tells the truth, which `fold_rules` relies on.
fn check_settled(p: &Problem) -> Result<(), String> {
    let Some((fold, settled)) = p.spec.fold.as_ref().and_then(|f| Some((f, f.settled?))) else { return Ok(()) };
    let (i, value) = (E::var("i", 64), E::var("value", fold.width));
    let given = p.call.guarantees().and(&i.ult(&p.call.count())).and(&settled(&p.call, &value));
    match solver::prove(&given.implies(&(fold.step)(&p.call, &i, &value).eq(&value)), SECONDS)? {
        Answer::Proven => Ok(()),
        Answer::Refuted(_) => Err("the spec is wrong about when its fold is settled".into()),
    }
}

/// Proves that a function with a loop at `at` is right. An error is why there is no proof,
/// which doesn't mean that the function is wrong.
pub fn prove(p: &Problem, at: u64) -> Result<(), String> {
    if p.spec.property.is_some() {
        return property::prove(p, at);
    }
    if p.call.pointers().next().is_none() || p.spec.fold.is_none() && p.spec.writes.is_none() {
        return Err(format!("the loop at {} does not go through a slice", p.describe(at)));
    }
    check_settled(p)?;
    let mut cuts = BTreeSet::from([at]);
    let mut attempt = 0;
    let mut last = String::new();
    'again: while attempt < ATTEMPTS {
        let samples = samples(p, &cuts)?;
        match with_cuts(p, &cuts, &samples, attempt) {
            Ok(()) => return Ok(()),
            Err(Failure::Loop(pc)) => {
                cuts.insert(pc);
                continue 'again;
            }
            Err(Failure::NoGuess(pc)) => {
                if attempt == 0 {
                    last = format!("found no pattern in the loop at {}", p.describe(pc));
                }
                break;
            }
            Err(Failure::Other(why)) => {
                if attempt == 0 {
                    last = why;
                }
                attempt += 1;
            }
        }
    }
    Err(last)
}

enum Failure {
    /// Paths have to be cut here too.
    Loop(u64),
    NoGuess(u64),
    Other(String),
}

impl From<String> for Failure {
    fn from(why: String) -> Failure {
        Failure::Other(why)
    }
}

fn with_cuts(p: &Problem, cuts: &BTreeSet<u64>, samples: &[Sample], attempt: usize) -> Result<(), Failure> {
    let mut heads: Vec<Head> = vec![];
    // The state in which a segment starts, and what is known about it. `None` is the
    // function's start, where nothing is done yet.
    let start = |heads: &[Head], from: Option<usize>| match from {
        None => (0, p.entry.clone(), E::bool(true), E::konst(0, 64)),
        Some(h) => {
            let head = &heads[h];
            let known = head.facts.iter().fold(E::bool(true), |all, f| all.and(f));
            (head.pc, head.state(p), known, E::var(DONE, 64))
        }
    };
    let run = |pc, state| {
        p.run((pc, state), Loops::Cut(cuts)).map_err(|halt| match halt {
            Halt::Loop(pc) => Failure::Loop(pc),
            Halt::TooLong | Halt::Garbage => Failure::Other("it has too many paths".into()),
        })
    };
    let find = |heads: &[Head], path: &Path| match path.end {
        End::Cut(pc) => heads.iter().position(|h| h.pc == pc),
        _ => None,
    };
    let given = |paths: &[Path], known: &E, k: &E, heads: &[Head]| {
        let stride = heads.iter().map(|h| h.stride).max().unwrap_or(1);
        p.guarantees(paths).and(known).and(&fold_rules(p, k, stride))
    };

    // Look for guesses that survive steps 1 and 2. This only has to find them: they are all
    // proved again below.
    let mut dirty: Vec<Option<usize>> = vec![None];
    while let Some(from) = dirty.pop() {
        let (pc, state, known, k) = start(&heads, from);
        let paths = run(pc, state)?;
        for path in &paths {
            if let End::Cut(pc) = path.end
                && find(&heads, path).is_none()
            {
                let head = Head::guess(p, samples, pc, &path.state, heads.len(), attempt);
                dirty.push(Some(heads.len()));
                heads.push(head.ok_or(Failure::NoGuess(pc))?);
            }
        }
        loop {
            let mut claims: Vec<(usize, Claim, E)> = vec![];
            for path in &paths {
                let Some(h) = find(&heads, path) else { continue };
                for (claim, holds) in heads[h].claims(p, &path.state)? {
                    claims.push((h, claim, path.cond.implies(&holds)));
                }
            }
            let all: Vec<E> = claims.iter().map(|(_, _, holds)| holds.clone()).collect();
            let env = match solver::prove_all(&given(&paths, &known, &k, &heads), &all, SECONDS)? {
                Answer::Proven => break,
                Answer::Refuted(env) => env,
            };
            // Drop what this shows to be wrong. Going backwards keeps the numbers of facts.
            let mut dropped = BTreeSet::new();
            let mut gone = BTreeSet::new();
            let mut changed = false;
            for (h, claim, holds) in claims.iter().rev() {
                if holds.eval(&env) != Some(0) {
                    continue;
                }
                dropped.insert(*h);
                match claim {
                    Claim::Parts => return Err(Failure::Other("the lanes do not add up".into())),
                    Claim::Memory => return Err(Failure::Other("memory does not follow a pattern".into())),
                    Claim::Holds(loc) if gone.insert((*h, Ok(*loc))) => {
                        if *loc == heads[*h].counter.0 {
                            return Err(Failure::Other("nothing counts the iterations".into()));
                        }
                        let guesses = heads[*h].guesses.get_mut(loc).unwrap();
                        guesses.remove(0);
                        // Another guess takes its place, which nothing has been checked against.
                        if !guesses.is_empty() {
                            changed = true;
                        }
                    }
                    Claim::Fact(i) => {
                        gone.insert((*h, Err(*i)));
                    }
                    Claim::Holds(_) => {}
                }
            }
            for (h, what) in gone.iter().rev() {
                if let Err(i) = what {
                    heads[*h].facts.remove(*i);
                }
            }
            if dropped.is_empty() {
                return Err(Failure::Other("Z3's counterexample shows nothing wrong".into()));
            }
            if changed {
                dirty = std::iter::once(None).chain((0..heads.len()).map(Some)).collect();
                break;
            }
            for h in dropped {
                if !dirty.contains(&Some(h)) {
                    dirty.push(Some(h));
                }
            }
            if from.is_some_and(|h| dirty.contains(&Some(h))) {
                // It has to start over from the weaker state, and is in the list for that.
                break;
            }
        }
    }

    // The proof: steps 1, 2 and 3, with invariants that no longer change. Nothing above has
    // to be trusted.
    for from in std::iter::once(None).chain((0..heads.len()).map(Some)) {
        let (pc, state, known, k) = start(&heads, from);
        let mut goals = vec![];
        let paths = run(pc, state)?;
        for path in &paths {
            let mut goal = |holds: E| goals.push(path.cond.implies(&holds));
            let Some(to) = find(&heads, path) else {
                p.rights(path).into_iter().for_each(goal);
                continue;
            };
            let head = &heads[to];
            head.claims(p, &path.state)?.into_iter().for_each(|(_, holds)| goal(holds));
            // `k` goes up to at most the length, or stays and moves on to a later loop. The
            // function starts only once, so nothing is needed there.
            if let Some(from) = from {
                let (done, count) = (head.done(p, &path.state)?, p.call.count());
                let closer = k.ult(&done).and(&count.ult(&done).not());
                goal(if head.order > heads[from].order { closer.or(&done.eq(&k)) } else { closer });
            }
        }
        match solver::prove_all(&given(&paths, &known, &k, &heads), &goals, SECONDS)? {
            Answer::Proven => {}
            Answer::Refuted(env) => {
                // This may be the reason. The state that it starts from may be impossible, so
                // it says nothing about faults.
                let taken = paths.iter().find(|path| path.cond.eval(&env) == Some(1));
                if let Some(End::Unsupported(why)) = taken.map(|path| &path.end) {
                    return Err(Failure::Other(why.clone()));
                }
                let place = if from.is_some() { format!("the loop at {}", p.describe(pc)) } else { "its start".into() };
                return Err(Failure::Other(format!("found no proof that it is right from {place} on")));
            }
        }
    }
    Ok(())
}

/// `value == guess`, except where the guess has bits that may be anything.
fn holds_for_some_garbage(value: &E, guess: &E) -> E {
    match guess.garbage_above(|name| name.contains("_upper")) {
        Some(known) => value.low(known).equals(&guess.low(known)),
        None => value.equals(guess),
    }
}
