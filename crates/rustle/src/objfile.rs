//! Reads functions and constants from an ELF object or executable.

use crate::arch::Arch;
use crate::code::{Code, Link, LinkKind, Place};
use object::elf;
use object::{
    Architecture, Object, ObjectKind, ObjectSection, ObjectSegment, ObjectSymbol, Relocation, RelocationFlags, RelocationTarget,
    SectionFlags, SectionIndex, SymbolIndex,
};
use std::collections::{BTreeMap, HashMap};
use std::sync::{Arc, Mutex};

pub fn architecture(file: &[u8]) -> Result<Arch, String> {
    let obj = object::File::parse(file).map_err(|e| e.to_string())?;
    match obj.architecture() {
        Architecture::Aarch64 => Ok(Arch::Aarch64),
        Architecture::X86_64 => Ok(Arch::X86_64),
        other => Err(format!("unsupported architecture {other:?}")),
    }
}

/// The code of `name`, and where it starts in the file.
pub fn function(file: &[u8], name: &str) -> Result<(Code, usize), String> {
    let obj = object::File::parse(file).map_err(|e| e.to_string())?;
    let symbol = obj
        .symbols()
        .find(|s| s.is_definition() && s.name() == Ok(name))
        .ok_or("no such function in the file")?;
    let (mut code, start) = read_function(&obj, &symbol)?;
    code.program = Some(Arc::new(Program { file: file.to_vec(), functions: Mutex::default() }));
    Ok((code, start))
}

/// What memory holds after an executable is loaded at `base`, from there on.
pub fn load(file: &[u8], base: u64) -> Result<Vec<u8>, String> {
    let obj = object::File::parse(file).map_err(|e| e.to_string())?;
    let end = obj.segments().map(|s| s.address() + s.size()).max().ok_or("nothing to load")?;
    let mut memory = vec![0; end as usize];
    for segment in obj.segments() {
        let data = segment.data().map_err(|e| e.to_string())?;
        memory[segment.address() as usize..][..data.len()].copy_from_slice(data);
    }
    for (at, change) in obj.dynamic_relocations().into_iter().flatten() {
        if !is_relative(&obj, &change) {
            return Err("it needs other files".into());
        }
        let value = base.wrapping_add(change.addend() as u64);
        memory[at as usize..][..8].copy_from_slice(&value.to_le_bytes());
    }
    Ok(memory)
}

/// Whether the loader puts the address of something in this file there.
fn is_relative(obj: &object::File, change: &Relocation) -> bool {
    let relative = match obj.architecture() {
        Architecture::Aarch64 => elf::R_AARCH64_RELATIVE,
        _ => elf::R_X86_64_RELATIVE,
    };
    matches!(change.flags(), RelocationFlags::Elf { r_type } if r_type == relative)
}

/// A file with the functions and constants that a function may use.
///
/// Its areas are `image`, which is a whole executable, and in an object file, `s` and a
/// number for a section, `g` and a number for a symbol's slot in the global offset table,
/// and `x` and a number for a symbol that is defined elsewhere.
pub struct Program {
    file: Vec<u8>,
    functions: Mutex<HashMap<Place, Option<Arc<Code>>>>,
}

impl std::fmt::Debug for Program {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(f, "a program of {} bytes", self.file.len())
    }
}

/// What constant memory holds.
pub enum Constant {
    Bytes(Vec<u8>),
    Address(Place),
}

impl Program {
    fn parse(&self) -> object::File<'_> {
        object::File::parse(&*self.file).expect("it was parsed before")
    }

    /// The function that starts at `place`.
    pub fn function_at(&self, place: &Place) -> Option<Arc<Code>> {
        let mut functions = self.functions.lock().unwrap();
        let find = || {
            let obj = self.parse();
            let is_there = |s: &object::Symbol| s.is_definition() && place_of(&obj, s) == *place;
            // Several names may be for the same code.
            let mut all = obj.symbols().filter(|s| s.kind() == object::SymbolKind::Text && s.size() > 0 && is_there(s));
            all.find_map(|s| read_function(&obj, &s).ok()).map(|(code, _)| Arc::new(code))
        };
        functions.entry(place.clone()).or_insert_with(find).clone()
    }

    /// The name of the symbol at `place`, which may be defined elsewhere.
    pub fn name_at(&self, place: &Place) -> Option<String> {
        if let Some(code) = self.function_at(place) {
            return Some(code.name.clone());
        }
        let obj = self.parse();
        let index = place.area.strip_prefix('x')?.parse().ok()?;
        obj.symbol_by_index(SymbolIndex(index)).ok()?.name().ok().map(String::from)
    }

    /// What is at `place`, if it can't change while the program runs.
    pub fn constant(&self, place: &Place, size: usize) -> Option<Constant> {
        let obj = self.parse();
        // A slot of the global offset table holds the symbol's address.
        if let Some(index) = place.area.strip_prefix('g') {
            let symbol = obj.symbol_by_index(SymbolIndex(index.parse().ok()?)).ok()?;
            return (place.offset == 0 && size == 8).then(|| Constant::Address(place_of(&obj, &symbol)));
        }
        let at = u64::try_from(place.offset).ok()?;
        let end = at.checked_add(size as u64)?;
        let is_fixed = |flags: SectionFlags| match flags {
            SectionFlags::Elf { sh_flags, .. } => {
                sh_flags & elf::SHF_WRITE == elf::SectionFlags(0) && sh_flags & elf::SHF_ALLOC != elf::SectionFlags(0)
            }
            _ => false,
        };
        if let Some(index) = place.area.strip_prefix('s') {
            let section = obj.section_by_index(SectionIndex(index.parse().ok()?)).ok()?;
            let changes = section.relocations().any(|(r, _)| r < end && at < r + 8);
            if !is_fixed(section.flags()) || changes {
                return None;
            }
            return section.data().ok()?.get(at as usize..end as usize).map(|b| Constant::Bytes(b.to_vec()));
        }
        if place.area != "image" {
            return None;
        }
        let section = obj.sections().find(|s| s.address() <= at && end <= s.address() + s.size() && s.address() != 0)?;
        let bytes = section.data().ok()?.get((at - section.address()) as usize..(end - section.address()) as usize)?;
        // What the loader changes before the program starts.
        let mut changes = obj.dynamic_relocations().into_iter().flatten().filter(|(r, _)| *r < end && at < r.saturating_add(8));
        let change = changes.next();
        if is_fixed(section.flags()) {
            return change.is_none().then(|| Constant::Bytes(bytes.to_vec()));
        }
        // It also fills in the global offset table, and then nothing writes to that.
        if section.name() != Ok(".got") || size != 8 {
            return None;
        }
        let value = match change {
            None if obj.kind() == ObjectKind::Executable => u64::from_le_bytes(bytes.try_into().ok()?),
            Some((r, change)) if r == at && is_relative(&obj, &change) => change.addend() as u64,
            _ => return None,
        };
        let inside = obj.sections().any(|s| s.address() != 0 && (s.address()..s.address() + s.size()).contains(&value));
        inside.then(|| Constant::Address(Place { area: "image".into(), offset: value as i64 }))
    }
}

fn place_of(obj: &object::File, symbol: &object::Symbol) -> Place {
    let (area, offset) = match symbol.section_index() {
        Some(_) if obj.kind() != ObjectKind::Relocatable => ("image".into(), symbol.address() as i64),
        Some(section) => (format!("s{}", section.0), symbol.address() as i64),
        None => (format!("x{}", symbol.index().0), 0),
    };
    Place { area, offset }
}

fn link(obj: &object::File, relocation: &Relocation) -> Link {
    let RelocationTarget::Symbol(index) = relocation.target() else { return unknown_link() };
    let Ok(symbol) = obj.symbol_by_index(index) else { return unknown_link() };
    let RelocationFlags::Elf { r_type } = relocation.flags() else { return unknown_link() };
    let kind = match (obj.architecture(), r_type) {
        (Architecture::Aarch64, elf::R_AARCH64_CALL26 | elf::R_AARCH64_JUMP26) => LinkKind::Jump,
        (Architecture::Aarch64, elf::R_AARCH64_ADR_PREL_PG_HI21) => LinkKind::Page,
        (Architecture::Aarch64, elf::R_AARCH64_ADR_GOT_PAGE) => LinkKind::PageGot,
        (
            Architecture::Aarch64,
            elf::R_AARCH64_ADD_ABS_LO12_NC
            | elf::R_AARCH64_LDST8_ABS_LO12_NC
            | elf::R_AARCH64_LDST16_ABS_LO12_NC
            | elf::R_AARCH64_LDST32_ABS_LO12_NC
            | elf::R_AARCH64_LDST64_ABS_LO12_NC
            | elf::R_AARCH64_LDST128_ABS_LO12_NC,
        ) => LinkKind::Low,
        (Architecture::Aarch64, elf::R_AARCH64_LD64_GOT_LO12_NC) => LinkKind::LowGot,
        (Architecture::X86_64, elf::R_X86_64_PC32 | elf::R_X86_64_PLT32) => LinkKind::Relative,
        (Architecture::X86_64, elf::R_X86_64_GOTPCREL | elf::R_X86_64_GOTPCRELX | elf::R_X86_64_REX_GOTPCRELX) => {
            LinkKind::RelativeGot
        }
        _ => LinkKind::Unknown,
    };
    let name = symbol.name().ok().filter(|n| !n.is_empty()).unwrap_or("an unnamed symbol").to_string();
    let got = Place { area: format!("g{}", index.0), offset: 0 };
    Link { name, kind, place: place_of(obj, &symbol), addend: relocation.addend(), got }
}

fn unknown_link() -> Link {
    Link { kind: LinkKind::Unknown, ..Link::from("something unknown") }
}

/// The code of a function without its program, and where it starts in the file.
fn read_function(obj: &object::File, symbol: &object::Symbol) -> Result<(Code, usize), String> {
    let section = symbol
        .section_index()
        .and_then(|i| obj.section_by_index(i).ok())
        .ok_or("the symbol has no section")?;
    let start = symbol
        .address()
        .checked_sub(section.address())
        .ok_or("the symbol is outside its section")?;
    let end = start.checked_add(symbol.size()).ok_or("bad symbol size")?;
    let data = section.data().map_err(|e| e.to_string())?;
    let bytes = data
        .get(start as usize..end as usize)
        .filter(|c| !c.is_empty())
        .ok_or("the function has no bytes")?
        .to_vec();
    // The linker would still change these bytes, so what they hold now must not be used.
    let is_object = obj.kind() == ObjectKind::Relocatable;
    let relocations = section.relocations().filter(|(at, _)| is_object && (start..end).contains(at));
    let links: BTreeMap<u64, Link> = relocations.map(|(at, r)| (at - start, link(obj, &r))).collect();
    let (section_offset, _) = section.file_range().ok_or("the section is not in the file")?;
    let name = symbol.name().unwrap_or("an unnamed function").to_string();
    let address = (!is_object).then_some(symbol.address());
    Ok((Code { name, bytes, links, address, program: None }, (section_offset + start) as usize))
}
