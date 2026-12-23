//! Compiles the subjects with `rustc`, which is not trusted.

use crate::arch::Arch;
use crate::specs::{SPECS, Spec};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU32, Ordering};

static COUNT: AtomicU32 = AtomicU32::new(0);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Opt {
    /// `cargo build`
    O0,
    /// `cargo build --release`
    O3,
    /// O3 without automatic SIMD code. It is only checked where that makes a difference.
    O3Scalar,
}

impl Opt {
    pub const ALL: [Opt; 3] = [Opt::O0, Opt::O3, Opt::O3Scalar];

    pub fn name(self) -> &'static str {
        match self {
            Opt::O0 => "O0",
            Opt::O3 => "O3",
            Opt::O3Scalar => "O3-scalar",
        }
    }
    /// The builds of a subject that are checked.
    pub fn checked(spec: &Spec) -> &'static [Opt] {
        if spec.vectorized { &Opt::ALL } else { &[Opt::O0, Opt::O3] }
    }
}

/// A name for a file or folder in `target`. Concurrent runs must not read each other's
/// half-written files.
fn unused_path(arch: Arch, opt: Opt, end: &str) -> Result<PathBuf, String> {
    let dir = root().join("target/rustle");
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let unique = COUNT.fetch_add(1, Ordering::Relaxed);
    Ok(dir.join(format!("subjects-{}-{}-{}-{unique}{end}", arch.name(), opt.name(), std::process::id())))
}

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn rustc(arch: Arch, opt: Opt) -> Command {
    let mut command = Command::new("rustc");
    command.args(["--edition=2024", "-Cpanic=abort", "-Ccodegen-units=1"]);
    command.args(match opt {
        Opt::O0 => &["-Copt-level=0"][..],
        Opt::O3 => &["-Copt-level=3"],
        Opt::O3Scalar => &["-Copt-level=3", "-Cno-vectorize-loops", "-Cno-vectorize-slp"],
    });
    command.arg(format!("--target={}", arch.triple()));
    command
}

fn run(command: &mut Command, arch: Arch) -> Result<(), String> {
    match command.status() {
        Ok(status) if status.success() => Ok(()),
        Ok(_) => Err(format!("rustc failed for {} (try scripts/setup.sh)", arch.triple())),
        Err(e) => Err(format!("cannot run rustc: {e}")),
    }
}

fn subjects(arch: Arch, opt: Opt, kind: &str, out: &Path) -> Result<(), String> {
    let mut command = rustc(arch, opt);
    command.arg(root().join("crates/subjects/src/lib.rs"));
    command.args(["--crate-name=subjects", "--crate-type=lib", kind, "-o"]).arg(out);
    run(&mut command, arch)
}

/// The object file's bytes, leaving nothing behind.
pub fn subjects_bytes(arch: Arch, opt: Opt) -> Result<Vec<u8>, String> {
    let path = unused_path(arch, opt, ".o")?;
    subjects(arch, opt, "--emit=obj", &path)?;
    let bytes = std::fs::read(&path).map_err(|e| e.to_string());
    let _ = std::fs::remove_file(&path);
    bytes
}

/// An object file with what this assembly says, in the syntax that Rust uses.
pub fn assemble(arch: Arch, text: &str) -> Result<Vec<u8>, String> {
    compile(arch, Opt::O0, &format!("#![no_std]\ncore::arch::global_asm!(r#\"{text}\"#);"))
}

/// The source of the subjects.
pub const SUBJECTS: &str = include_str!("../../subjects/src/lib.rs");

/// The object file for this source of a library.
pub fn compile(arch: Arch, opt: Opt, source: &str) -> Result<Vec<u8>, String> {
    let (path, out) = (unused_path(arch, opt, ".rs")?, unused_path(arch, opt, ".o")?);
    std::fs::write(&path, source).map_err(|e| e.to_string())?;
    let mut command = rustc(arch, opt);
    command.args(["--crate-name=source", "--crate-type=lib", "--emit=obj", "-o"]).arg(&out).arg(&path);
    let bytes = run(&mut command, arch).and_then(|()| std::fs::read(&out).map_err(|e| e.to_string()));
    let _ = (std::fs::remove_file(&path), std::fs::remove_file(&out));
    bytes
}

/// The same as `subjects_bytes` in an executable, linked with the standard library's core. It doesn't do anything
/// when it is run.
pub fn executable_bytes(arch: Arch, opt: Opt) -> Result<Vec<u8>, String> {
    let dir = unused_path(arch, opt, "")?;
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let bytes = link(arch, opt, &dir);
    let _ = std::fs::remove_dir_all(&dir);
    bytes
}

const MAIN: &str = "#![no_std]
#![no_main]
extern crate subjects;
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { loop {} }
#[unsafe(no_mangle)]
extern \"C\" fn _start() -> ! { loop {} }
";
/// What `core` expects from others, for code that the subjects don't use.
const MISSING: [&str; 6] = ["memcpy", "memmove", "memset", "memcmp", "bcmp", "rust_eh_personality"];

fn link(arch: Arch, opt: Opt, dir: &Path) -> Result<Vec<u8>, String> {
    let (lib, main, out) = (dir.join("libsubjects.rlib"), dir.join("main.rs"), dir.join("main"));
    subjects(arch, opt, "--emit=link", &lib)?;
    std::fs::write(&main, MAIN).map_err(|e| e.to_string())?;
    let mut command = rustc(arch, opt);
    // This linker comes with rustc, and works for any target.
    command.args(["-Clinker=rust-lld", "-Clinker-flavor=ld.lld"]);
    if opt == Opt::O0 {
        // Leaves the global offset table in use, which the linker avoids where it can.
        command.arg("-Clink-arg=--no-relax");
    }
    command.args(MISSING.map(|name| format!("-Clink-arg=--defsym={name}=_start")));
    command.args(SPECS.iter().map(|spec| format!("-Clink-arg=--undefined={}", spec.name)));
    command.arg("--extern").arg(format!("subjects={}", lib.display())).arg(&main).arg("-o").arg(&out);
    run(&mut command, arch)?;
    std::fs::read(&out).map_err(|e| e.to_string())
}
