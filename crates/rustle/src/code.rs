//! A function's bytes, with what it refers to outside itself.

use crate::objfile::Program;
use std::collections::BTreeMap;
use std::sync::Arc;

#[derive(Clone, Debug, Default)]
pub struct Code {
    pub name: String,
    pub bytes: Vec<u8>,
    /// Where the linker will change the bytes, and what for.
    pub links: BTreeMap<u64, Link>,
    /// Where the function is in memory, relative to its executable. Object files don't say.
    pub address: Option<u64>,
    /// The file that it comes from, which has the functions that it calls and its constants.
    pub program: Option<Arc<Program>>,
}

/// Something that the linker fills in.
#[derive(Clone, Debug)]
pub struct Link {
    /// The symbol's name.
    pub name: String,
    pub kind: LinkKind,
    pub place: Place,
    pub addend: i64,
    /// The symbol's slot in the global offset table.
    pub got: Place,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LinkKind {
    /// The target of a call or jump.
    Jump,
    /// The distance from here to the symbol, or to its slot in the global offset table.
    Relative,
    RelativeGot,
    /// The upper and lower part of the symbol's address, or of its slot's.
    Page,
    PageGot,
    Low,
    LowGot,
    Unknown,
}

/// An address that isn't known until the program is loaded: a distance from the start of
/// some area.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Place {
    pub area: String,
    pub offset: i64,
}

impl Link {
    /// The symbol's address, with the addend.
    pub fn target(&self) -> Place {
        Place { area: self.place.area.clone(), offset: self.place.offset.wrapping_add(self.addend) }
    }
}

/// A call to a function about which only the name is known.
impl From<&str> for Link {
    fn from(name: &str) -> Link {
        let place = Place { area: String::new(), offset: 0 };
        Link { name: name.into(), kind: LinkKind::Jump, place: place.clone(), addend: 0, got: place }
    }
}

impl Code {
    /// What the linker would put into the `len` bytes at `pc`, if anything, and where.
    pub fn link(&self, pc: u64, len: usize) -> Option<(u64, &Link)> {
        self.links.range(pc..pc + len as u64).next().map(|(at, link)| (*at, link))
    }
    /// Where `offset` is, in an executable.
    pub fn place(&self, offset: u64) -> Option<Place> {
        let offset = self.address?.wrapping_add(offset) as i64;
        Some(Place { area: "image".into(), offset })
    }
    pub fn contains(&self, offset: u64) -> bool {
        offset < self.bytes.len() as u64
    }
}

impl From<Vec<u8>> for Code {
    fn from(bytes: Vec<u8>) -> Code {
        Code { bytes, ..Code::default() }
    }
}
