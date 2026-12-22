use rustle::arch::Arch;
use rustle::build::Opt;
use rustle::specs::SPECS;
use rustle::verify::{self, Verdict};
use rustle::{build, objfile};
use std::process::ExitCode;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

const USAGE: &str = "usage:
  rustle verify            compile the subjects for both targets at O0 and O3, prove each
                           against its spec, and prove that those without loops agree
  rustle verify FILE...    prove the subjects in existing object files or executables
  rustle verify --only NAME [FILE...]
                           the same for one subject
  rustle emit ARCH OPT FILE
                           write the subjects, compiled for aarch64 or x86_64 at
                           O0, O3 or O3-scalar (without SIMD), to an object FILE
  rustle link ARCH OPT FILE
                           the same, but FILE is an executable";

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    let result = match args[..] {
        ["verify", "--only", name, ref files @ ..] if SPECS.iter().any(|s| s.name == name) => verify(files, Some(name)),
        ["verify", ref files @ ..] if !files.iter().any(|f| f.starts_with('-')) => verify(files, None),
        ["emit", arch, opt, file] => emit(arch, opt, file, build::subjects_bytes),
        ["link", arch, opt, file] => emit(arch, opt, file, build::executable_bytes),
        _ => {
            eprintln!("{USAGE}");
            return ExitCode::from(2);
        }
    };
    match result {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(e) => {
            eprintln!("error: {e}");
            ExitCode::from(2)
        }
    }
}

type Build = fn(Arch, Opt) -> Result<Vec<u8>, String>;

fn emit(arch: &str, opt: &str, file: &str, build: Build) -> Result<bool, String> {
    let arch = Arch::ALL.into_iter().find(|a| a.name() == arch).ok_or("unknown architecture")?;
    let opt = Opt::ALL.into_iter().find(|o| o.name() == opt).ok_or("unknown optimization level")?;
    std::fs::write(file, build(arch, opt)?).map_err(|e| format!("{file}: {e}"))?;
    Ok(true)
}

fn verify(files: &[&str], only: Option<&str>) -> Result<bool, String> {
    let mut binaries = vec![];
    if files.is_empty() {
        for arch in Arch::ALL {
            for opt in Opt::ALL {
                let name = format!("{} {}", arch.name(), opt.name());
                binaries.push((name, arch, Some(opt), build::subjects_bytes(arch, opt)?));
            }
        }
    }
    for file in files {
        let bytes = std::fs::read(file).map_err(|e| format!("{file}: {e}"))?;
        binaries.push((file.to_string(), objfile::architecture(&bytes)?, None, bytes));
    }

    // Every proof is independent of the others, so they can run at the same time.
    type Job<'a> = Box<dyn Fn() -> Option<Verdict> + Send + Sync + 'a>;
    let mut jobs: Vec<(&str, String, Job)> = vec![];
    // How long each job may take, roughly: the bytes of code that it proves.
    let mut sizes: Vec<usize> = vec![];
    for spec in SPECS.iter().filter(|s| only.is_none_or(|name| s.name == name)) {
        let mut found = vec![];
        for (name, arch, opt, file) in &binaries {
            if opt.is_some_and(|opt| !Opt::checked(spec).contains(&opt)) {
                continue;
            }
            match objfile::function(file, spec.name) {
                Ok((code, _)) => {
                    let what = format!("{name:<16} meets its spec ({} bytes)", code.bytes.len());
                    let (arch, of) = (*arch, code.clone());
                    sizes.push(code.bytes.len());
                    jobs.push((spec.name, what, Box::new(move || Some(verify::meets_spec(arch, &of, spec)))));
                    found.push((name, arch, code));
                }
                Err(e) => {
                    sizes.push(0);
                    jobs.push((spec.name, name.clone(), Box::new(move || Some(Verdict::Rejected(e.clone())))));
                }
            }
        }
        for pair in found.windows(2) {
            let [(name_a, a, code_a), (name_b, b, code_b)] = pair else { unreachable!() };
            let what = format!("{name_a} and {name_b} agree");
            let (a, b, code_a, code_b) = (*a, *b, code_a.clone(), code_b.clone());
            // Those with loops both meet a spec that says all there is to say.
            sizes.push(0);
            jobs.push((spec.name, what, Box::new(move || verify::agree((a, &code_a), (b, &code_b), spec))));
        }
    }

    let results: Vec<OnceLock<Option<Verdict>>> = jobs.iter().map(|_| OnceLock::new()).collect();
    let next = AtomicUsize::new(0);
    // The longest first, so that none is left to run on its own at the end. They are printed
    // in the order of the specs all the same.
    let mut order: Vec<usize> = (0..jobs.len()).collect();
    order.sort_by_key(|i| std::cmp::Reverse(sizes[*i]));
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get().div_ceil(2));
    std::thread::scope(|s| {
        for _ in 0..threads {
            s.spawn(|| {
                loop {
                    let Some(&i) = order.get(next.fetch_add(1, Relaxed)) else { break };
                    let (_, _, job) = &jobs[i];
                    let _ = results[i].set(job());
                }
            });
        }
    });

    let (mut proven, mut total, mut heading) = (0, 0, "");
    for ((name, what, _), result) in jobs.iter().zip(results) {
        if *name != heading {
            println!("{name}");
            heading = name;
        }
        let Some(verdict) = result.into_inner().unwrap() else { continue };
        total += 1;
        match verdict {
            Verdict::Proven => {
                proven += 1;
                println!("  proven    {what}");
            }
            Verdict::Refuted { call, why, .. } => println!("  WRONG     {what}: {call} {why}"),
            Verdict::Rejected(why) => println!("  REJECTED  {what}: {why}"),
        }
    }
    println!("\n{proven} of {total} proven");
    Ok(proven == total)
}
