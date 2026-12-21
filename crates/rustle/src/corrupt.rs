//! Breaks executables one bit at a time, to see whether Rustle notices.

use crate::arch::Arch;
use crate::build::{self, Opt};
use crate::objfile;
use crate::solver;
use crate::specs::{SPECS, Spec};
use crate::verify::{self, Verdict};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::time::Instant;

/// An executable that Rustle finds correct for one spec, though it may have a flipped bit.
pub struct Accepted<'a> {
    pub file: &'a [u8],
    pub spec: &'static Spec,
    /// Where the function under test is, relative to where the file is loaded.
    pub address: u64,
    /// Says which bit was flipped, if any.
    pub what: String,
}

struct Job<'a> {
    file: &'a [u8],
    spec: &'static Spec,
    what: String,
    /// Which bit of the file to flip.
    flip: Option<usize>,
}

/// Which bits of functions with a property are flipped, since each takes seconds to check. It
/// has no factor in common with 8 or 32, so that every bit of a byte or instruction has its turn.
const SAMPLE: usize = 97;

/// Which part to do, from 1 on, of how many.
fn part() -> (usize, usize) {
    let Ok(text) = std::env::var("RUSTLE_SWEEP_PART") else { return (1, 1) };
    let numbers = text.split_once('/').and_then(|(i, n)| Some((i.parse().ok()?, n.parse().ok()?)));
    let (part, parts) = numbers.expect("RUSTLE_SWEEP_PART is like 1/8");
    assert!(1 <= part && part <= parts, "there is no part {part} of {parts}");
    (part, parts)
}

/// Flips each bit of each subject at `opt` and of every function that it calls, one at a
/// time. What Rustle still accepts is given to a checker, which should run it. There is one
/// checker for each of `threads`, from `checker(seed)`.
///
/// `RUSTLE_SWEEP_STEP=n` tries only every `n`th bit, for a quick look. Of searches and sorts,
/// this never tries more than every `SAMPLE`th. `RUSTLE_SWEEP_PART=1/8` does the first of eight
/// parts, which together are the whole.
pub fn sweep<C: FnMut(&Accepted)>(arch: Arch, opt: Opt, threads: u64, checker: impl Fn(u64) -> C + Sync) {
    let step = std::env::var("RUSTLE_SWEEP_STEP").map_or(1, |n| n.parse().expect("RUSTLE_SWEEP_STEP is a number"));
    let file = &build::executable_bytes(arch, opt).unwrap();
    let specs: Vec<&'static Spec> = SPECS.iter().filter(|s| Opt::checked(s).contains(&opt)).collect();
    // The proofs of the originals come first, since they answer many of the questions about the others.
    let originals = specs.iter().map(|&spec| Job { file, spec, what: format!("{} at {}", spec.name, opt.name()), flip: None });
    let mut jobs: Vec<Job> = originals.collect();
    let firsts = jobs.len();
    for spec in specs {
        let (code, _) = objfile::function(file, spec.name).unwrap();
        for function in verify::functions(arch, &code, spec) {
            let (found, start) = objfile::function(file, &function.name).unwrap();
            assert_eq!(found.address, function.address, "two functions are called {}", function.name);
            jobs.extend((0..function.bytes.len() * 8).map(|bit| {
                let what = format!("{} at {} with bit {bit} of {} flipped", spec.name, opt.name(), function.name);
                Job { file, spec, what, flip: Some(start * 8 + bit) }
            }));
        }
    }
    let mut counts = [0, 0];
    jobs.retain(|job| {
        let is_slow = job.spec.property.is_some();
        let n = &mut counts[is_slow as usize];
        *n += job.flip.is_some() as usize;
        job.flip.is_none() || *n % if is_slow { step.max(SAMPLE) } else { step } == 0
    });
    let whole = jobs.len() - firsts;
    let (part, parts) = part();
    let mut n = 0;
    jobs.retain(|job| {
        n += job.flip.is_some() as usize;
        job.flip.is_none() || n % parts == part % parts
    });
    println!("part {part} of {parts}: {} of {whole} corruptions", jobs.len() - firsts);
    let began = Instant::now();

    let (next, accepted) = (AtomicUsize::new(0), AtomicUsize::new(0));
    let work = |jobs: &[Job], seed| {
        let mut check = checker(seed);
        loop {
            let i = next.fetch_add(1, Relaxed);
            let Some(job) = jobs.get(i) else { break };
            if i * 20 / jobs.len() != (i + 1) * 20 / jobs.len() {
                println!("{:4} s: {} of {}, {}", began.elapsed().as_secs(), i + 1, jobs.len(), job.what);
            }
            let mut file = job.file.to_vec();
            if let Some(bit) = job.flip {
                file[bit / 8] ^= 1 << (bit % 8);
            }
            let (code, _) = objfile::function(&file, job.spec.name).unwrap();
            let is_proven = matches!(verify::prove(arch, &code, job.spec), Verdict::Proven);
            // Otherwise a corruption could seem to be caught when nothing checked it.
            assert_eq!(solver::failure(), None, "nothing can be said about {}", job.what);
            assert!(is_proven || job.flip.is_some(), "{} is not proven", job.what);
            if is_proven {
                accepted.fetch_add(job.flip.is_some() as usize, Relaxed);
                let address = code.address.expect("it is in an executable");
                check(&Accepted { file: &file, spec: job.spec, address, what: job.what.clone() });
            }
        }
    };
    let all = |jobs: &[Job]| {
        next.store(0, Relaxed);
        std::thread::scope(|s| {
            for seed in 0..threads {
                let work = &work;
                s.spawn(move || work(jobs, seed));
            }
        });
    };
    let (originals, broken) = jobs.split_at(firsts);
    all(originals);
    all(broken);
    let accepted = accepted.into_inner();
    println!("{} {}: {} corruptions caught, {accepted} harmless", arch.name(), opt.name(), broken.len() - accepted);
    // The rest is mostly in panics that can't happen.
    assert!(broken.len() > accepted * 2);
}
