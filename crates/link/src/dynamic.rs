use crate::elf::{Section, put_symbol};
use crate::image::{addresses_in_pools, Addresses, Home, Plan};
use crate::shared::SharedLibrary;
use crate::signature::Seal;
use crate::{LinkError, Program, start};
use dream_base::FxHashMap;
use dream_ir::{FuncId, Sym};
use dream_obj::{AT_LOAD, AT_UNLOAD, Arch, EXPORT_PREFIX, Form, MAY_BE_MISSING, Os, OwnPlace, Target, WORDS_OF_LIBC_ON_FREEBSD, extern_of, may_be_missing};

const INTERPRETER: &[u8] = b"/lib64/ld-linux-x86-64.so.2\0";
const INTERPRETER_ON_ARM: &[u8] = b"/lib/ld-linux-aarch64.so.1\0";
const INTERPRETER_ON_ANDROID: &[u8] = b"/system/bin/linker64\0";
const INTERPRETER_ON_RISCV: &[u8] = b"/lib/ld-linux-riscv64-lp64d.so.1\0";
const INTERPRETER_ON_FREEBSD: &[u8] = b"/libexec/ld-elf.so.1\0";
pub fn interpreter(target: Target) -> &'static [u8] {
    match target.arch {
        _ if target.os == Os::Android => INTERPRETER_ON_ANDROID,
        _ if target.os == Os::FreeBsd => INTERPRETER_ON_FREEBSD,
        Arch::A64 => INTERPRETER_ON_ARM,
        Arch::Rv64 => INTERPRETER_ON_RISCV,
        _ => INTERPRETER,
    }
}
pub const LIBC: &str = "c";
pub const ATTACH: &str = "attach";

pub const SLOT_SIZE: u64 = 8;
const SYMBOL_SIZE: usize = 24;
pub const RELOCATION_SIZE: usize = 24;
const ENTRY_SIZE: usize = 16;

const SHT_STRTAB: u32 = 3;
const SHT_RELA: u32 = 4;
const SHT_DYNSYM: u32 = 11;
const SHT_GNU_HASH: u32 = 0x6fff_fff6;
const SHT_GNU_VERNEED: u32 = 0x6fff_fffe;
const SHT_GNU_VERSYM: u32 = 0x6fff_ffff;
const SHF_ALLOC: u64 = 2;

const GLOBAL_FUNCTION: u8 = 1 << 4 | 2;
const WEAK_FUNCTION: u8 = 2 << 4 | 2;
const GLOBAL_OBJECT: u8 = 1 << 4 | 1;
const WEAK_OBJECT: u8 = 2 << 4 | 1;

pub struct Kinds {
    slot: u64,
    pointer: u64,
    pub from_base: u64,
    from_thread: u64,
    asks_for_thread: u64,
}
pub fn kinds(arch: Arch) -> Kinds {
    match arch {
        Arch::X64 => Kinds { slot: 6, pointer: 1, from_base: 8, from_thread: 18, asks_for_thread: 36 },
        Arch::A64 => Kinds { slot: 1025, pointer: 257, from_base: 1027, from_thread: 1030, asks_for_thread: 1031 },
        Arch::Rv64 => Kinds { slot: 5, pointer: 2, from_base: 3, from_thread: 11, asks_for_thread: 12 },
        Arch::Wasm32 => unreachable!("a WebAssembly module is not written by this part of the compiler"),
    }
}

const DT_NEEDED: u64 = 1;
const DT_INIT_ARRAY: u64 = 25;
const DT_FINI_ARRAY: u64 = 26;
const DT_INIT_ARRAYSZ: u64 = 27;
const DT_FINI_ARRAYSZ: u64 = 28;
const DT_STRTAB: u64 = 5;
const DT_SYMTAB: u64 = 6;
pub const DT_RELA: u64 = 7;
pub const DT_RELASZ: u64 = 8;
pub const DT_RELAENT: u64 = 9;
const DT_STRSZ: u64 = 10;
const DT_SYMENT: u64 = 11;
const DT_INIT: u64 = 12;
const DT_SONAME: u64 = 14;
const DT_DEBUG: u64 = 21;
const DT_RUNPATH: u64 = 29;
const DT_FLAGS: u64 = 30;
const DT_GNU_HASH: u64 = 0x6fff_fef5;
const DT_VERSYM: u64 = 0x6fff_fff0;
pub const DT_FLAGS_1: u64 = 0x6fff_fffb;
const DT_VERNEED: u64 = 0x6fff_fffe;
const DT_VERNEEDNUM: u64 = 0x6fff_ffff;
const BIND_NOW: u64 = 8;
const STATIC_TLS: u64 = 16;
pub const NOW: u64 = 1;
pub const PIE: u64 = 0x0800_0000;

const UNVERSIONED: u16 = 1;
const FIRST_NAMED_VERSION: u16 = 2;

#[derive(Clone, Copy, Default)]
pub struct Needs<'a> {
    pub libraries: &'a [SharedLibrary],
    pub search: &'a [String],
    pub name: Option<&'a str>,
    pub seal: Option<&'a Seal>,
}

struct Texts {
    bytes: Vec<u8>,
    known: FxHashMap<String, u32>,
}
impl Texts {
    fn add(&mut self, text: &str) -> u32 {
        if let Some(at) = self.known.get(text) {
            return *at;
        }
        let at = self.bytes.len() as u32;
        self.bytes.extend(text.as_bytes());
        self.bytes.push(0);
        self.known.insert(text.into(), at);
        at
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum LastSlot {
    None,
    PlaceOfThread,
    AsksForThread,
}
impl LastSlot {
    fn size(self) -> u64 {
        match self {
            LastSlot::None => 0,
            LastSlot::AsksForThread => 2 * SLOT_SIZE,
            _ => SLOT_SIZE,
        }
    }
}

pub struct Tables {
    form: Form,
    lies_anywhere: bool,
    pub starts_with_rebase: bool,
    kinds: Kinds,
    last: LastSlot,
    texts: Vec<u8>,
    imports: Vec<(u32, bool)>,
    pub slots: Vec<Option<u32>>,
    exports: Vec<(u32, Sym, bool)>,
    hash: Vec<u8>,
    versions: Vec<u8>,
    needed_versions: Vec<u8>,
    files_with_versions: u32,
    entries: Vec<(u64, u64)>,
    of_import: FxHashMap<FuncId, u32>,
    relocated: usize,
}

fn elf_hash(name: &str) -> u32 {
    name.bytes().fold(0u32, |h, b| {
        let h = (h << 4).wrapping_add(b as u32);
        let high = h & 0xf000_0000;
        (h ^ high >> 24) & !high
    })
}
fn gnu_hash(name: &str) -> u32 {
    name.bytes().fold(5381u32, |h, b| h.wrapping_mul(33).wrapping_add(b as u32))
}

fn words(out: &mut Vec<u8>, words: &[u32]) {
    out.extend(words.iter().flat_map(|w| w.to_le_bytes()));
}

pub struct Exported {
    pub name: String,
    pub is: Sym,
    pub is_weak: bool,
}

pub fn exported(p: &Program<'_>, plan: &Plan<'_>) -> Vec<Exported> {
    let named = plan.text.functions.iter().filter_map(|f| {
        let d = &p.module.decls[f.function];
        d.name.strip_prefix(EXPORT_PREFIX).filter(|_| d.attrs.export).map(|name| {
            let weak = name.strip_suffix(MAY_BE_MISSING);
            Exported { name: weak.unwrap_or(name).to_string(), is: Sym::Func(f.function), is_weak: weak.is_some() }
        })
    });
    let places = plan.globals.homes.iter().filter_map(|g| {
        let own = OwnPlace::read(&p.module.globals[g.0].name).filter(|own| !own.symbol.is_empty())?;
        Some(Exported { name: own.symbol.to_string(), is: Sym::Global(g.0), is_weak: own.is_weak })
    });
    let mut all: Vec<_> = named.chain(places).collect();
    all.sort_by(|a, b| a.name.cmp(&b.name));
    all
}

fn table_of_hashes(exports: &mut [Exported], first: usize) -> Vec<u8> {
    let buckets = (exports.len() / 4).max(1) as u32;
    let filter_words = (exports.len() / 8).next_power_of_two().max(1);
    exports.sort_by_key(|e| gnu_hash(&e.name) % buckets);
    let mut filter = vec![0u64; filter_words];
    let mut starts = vec![0u32; buckets as usize];
    let mut chains = vec![0u32; exports.len()];
    const SHIFT: u32 = 6;
    for (i, e) in exports.iter().enumerate() {
        let h = gnu_hash(&e.name);
        filter[(h / 64) as usize % filter_words] |= 1 << (h % 64) | 1 << ((h >> SHIFT) % 64);
        let b = &mut starts[(h % buckets) as usize];
        if *b == 0 {
            *b = (first + i) as u32;
        }
        let is_last = exports.get(i + 1).is_none_or(|n| gnu_hash(&n.name) % buckets != h % buckets);
        chains[i] = h & !1 | is_last as u32;
    }
    let mut out = vec![];
    words(&mut out, &[buckets, first as u32, filter_words as u32, SHIFT]);
    out.extend(filter.iter().flat_map(|w| w.to_le_bytes()));
    words(&mut out, &starts);
    words(&mut out, &chains);
    out
}

impl Tables {
    pub fn new(p: &Program<'_>, plan: &Plan<'_>) -> Result<Tables, LinkError> {
        let (form, lies_anywhere) = (p.target.form, p.target.lies_anywhere());
        let mut texts = Texts { bytes: vec![0], known: FxHashMap::default() };
        let mut entries = vec![];
        let mut names: Vec<(&str, &SharedLibrary, bool)> = vec![];
        let library = |name: &str| p.needs.libraries.iter().find(|l| l.name == name).ok_or_else(|| LinkError::UnknownLibrary { library: name.into() });
        let of_libc = library(LIBC)?;
        names.extend(start::first_imports(p.target).iter().map(|n| (*n, of_libc, false)));
        let mut known: FxHashMap<(&str, &str), u32> = names.iter().enumerate().map(|(i, n)| ((n.0, &*n.1.name), i as u32)).collect();
        let mut slots = vec![];
        for f in &plan.live.externs {
            let name = &p.module.decls[*f].name;
            let (symbol, from) = extern_of(name).expect("imports have the prefix");
            let is_weak = may_be_missing(name);
            let from = from.unwrap_or(LIBC);
            if from.is_empty() {
                assert_eq!(symbol, ATTACH, "the start code has only this function");
                slots.push(None);
                continue;
            }
            let library = library(from)?;
            let slot = *known.entry((symbol, &library.name)).or_insert_with(|| {
                names.push((symbol, library, is_weak));
                names.len() as u32 - 1
            });
            names[slot as usize].2 &= is_weak;
            slots.push(Some(slot));
        }
        let mut files: Vec<(&str, Vec<(&str, u16)>)> = vec![];
        let mut versions = vec![0u16];
        let mut next_version = FIRST_NAMED_VERSION;
        let mut imports = vec![];
        for (symbol, library, is_weak) in &names {
            let library = library.holder(symbol);
            let found = library.find(symbol);
            if found.is_none() && !is_weak {
                return Err(LinkError::UnknownSymbol { symbol: symbol.to_string(), library: library.name.clone() });
            }
            imports.push((texts.add(symbol), *is_weak));
            let at = files.iter().position(|f| f.0 == library.file).unwrap_or_else(|| {
                files.push((&library.file, vec![]));
                files.len() - 1
            });
            versions.push(match found.and_then(|f| f.version) {
                None => UNVERSIONED,
                Some(v) => match files[at].1.iter().find(|x| x.0 == v) {
                    Some(x) => x.1,
                    None => {
                        files[at].1.push((v, next_version));
                        next_version += 1;
                        next_version - 1
                    }
                },
            });
        }
        let libc = library(LIBC)?;
        if !files.iter().any(|f| f.0 == libc.file) {
            files.push((&libc.file, vec![]));
        }
        entries.extend(files.iter().map(|f| (DT_NEEDED, texts.add(f.0) as u64)));
        let mut needed_versions = vec![];
        let with_versions = files.iter().filter(|f| !f.1.is_empty()).count();
        for (i, (file, versions)) in files.iter().filter(|f| !f.1.is_empty()).enumerate() {
            let size = 16 + versions.len() as u32 * 16;
            needed_versions.extend([1, versions.len() as u16].map(u16::to_le_bytes).concat());
            words(&mut needed_versions, &[texts.add(file), 16, if i + 1 == with_versions { 0 } else { size }]);
            for (k, (name, index)) in versions.iter().enumerate() {
                words(&mut needed_versions, &[elf_hash(name)]);
                needed_versions.extend([0, *index].map(u16::to_le_bytes).concat());
                words(&mut needed_versions, &[texts.add(name), if k + 1 == versions.len() { 0 } else { 16 }]);
            }
        }
        let mut exports = if form == Form::Static { vec![] } else { exported(p, plan) };
        if form != Form::Library {
            exports.retain(|e| p.target.os == Os::FreeBsd && WORDS_OF_LIBC_ON_FREEBSD.contains(&&*e.name));
        }
        let hash = if lies_anywhere || !exports.is_empty() { table_of_hashes(&mut exports, names.len() + 1) } else { vec![] };
        versions.extend(exports.iter().map(|_| UNVERSIONED));
        if let Some(name) = p.needs.name {
            entries.push((DT_SONAME, texts.add(name) as u64));
        }
        if !p.needs.search.is_empty() {
            entries.push((DT_RUNPATH, texts.add(&p.needs.search.join(":")) as u64));
        }
        let exports = exports.iter().map(|e| (texts.add(&e.name), e.is, e.is_weak)).collect();
        let of_import: FxHashMap<FuncId, u32> = plan.live.externs.iter().zip(&slots).filter_map(|(f, s)| Some((*f, (*s)?))).collect();
        let pointers = plan.globals.homes.iter().filter(|g| g.1 != Home::Zeroed).flat_map(|g| &p.module.globals[g.0].relocs);
        let runs_early = plan.globals.homes.iter().any(|g| OwnPlace::read(&p.module.globals[g.0].name).is_some_and(|own| own.is_called()));
        let starts_with_rebase = lies_anywhere && form == Form::Hosted && !runs_early;
        let all_by_loader = lies_anywhere && !starts_with_rebase;
        let of_loader = pointers.filter(|r| all_by_loader || matches!(r.1, Sym::Func(f) if of_import.contains_key(&f))).count();
        let relocated = of_loader + if all_by_loader { addresses_in_pools(p, &plan.text).count() } else { 0 };
        let last = match p.target {
            t if t.asks_for_thread() => LastSlot::AsksForThread,
            t if start::runs_when_loaded(t).is_some() => LastSlot::None,
            t if form == Form::Library || t.arch.has_fixed_words() => LastSlot::PlaceOfThread,
            _ => LastSlot::None,
        };
        Ok(Tables {
            form,
            lies_anywhere,
            starts_with_rebase,
            kinds: kinds(p.target.arch),
            last,
            texts: texts.bytes,
            imports,
            slots,
            exports,
            hash,
            versions: versions.iter().flat_map(|v| v.to_le_bytes()).collect(),
            needed_versions,
            files_with_versions: with_versions as u32,
            entries,
            of_import,
            relocated,
        })
    }

    pub fn is_import(&self, target: Sym) -> bool {
        matches!(target, Sym::Func(f) if self.of_import.contains_key(&f))
    }
    fn relocations(&self) -> usize {
        self.relocated + self.imports.len() + (self.last != LastSlot::None) as usize
    }
    pub fn slots_size(&self) -> u64 {
        self.imports.len() as u64 * SLOT_SIZE + self.last.size()
    }
    pub fn last_slot(&self, slots: u64) -> u64 {
        slots + self.imports.len() as u64 * SLOT_SIZE
    }
    pub fn dynamic_size(&self) -> u64 {
        ((self.entries.len() + 20) * ENTRY_SIZE) as u64
    }

    pub fn sections(&self, first: u32) -> [Section; 6] {
        let section = |name, kind, size: usize, align, entry_size: usize| Section { name, kind, flags: SHF_ALLOC, size: size as u64, align, entry_size: entry_size as u64, ..Default::default() };
        let (symbols, texts) = (first, first + 1);
        [
            Section { link: texts, info: 1, ..section(".dynsym", SHT_DYNSYM, (1 + self.imports.len() + self.exports.len()) * SYMBOL_SIZE, 8, SYMBOL_SIZE) },
            section(".dynstr", SHT_STRTAB, self.texts.len(), 1, 0),
            Section { link: symbols, ..section(".gnu.hash", SHT_GNU_HASH, self.hash.len(), 8, 0) },
            Section { link: symbols, ..section(".gnu.version", SHT_GNU_VERSYM, self.versions.len(), 2, 2) },
            Section { link: texts, info: self.files_with_versions, ..section(".gnu.version_r", SHT_GNU_VERNEED, self.needed_versions.len(), 8, 0) },
            Section { link: symbols, ..section(".rela.dyn", SHT_RELA, self.relocations() * RELOCATION_SIZE, 8, RELOCATION_SIZE) },
        ]
    }

    pub fn put(&self, p: &Program<'_>, plan: &Plan<'_>, addresses: &Addresses, homes: [u64; 4], section_at: &dyn Fn(u64) -> u16, placed: &[Section], slots: u64, image: &mut [u8]) {
        let [symbols, texts, hash, versions, needed, relocations] = placed else { unreachable!() };
        let at = |s: &Section| s.offset as usize;
        for (i, (name, is_weak)) in self.imports.iter().enumerate() {
            put_symbol(&mut image[at(symbols) + (i + 1) * SYMBOL_SIZE..], *name, if *is_weak { WEAK_FUNCTION } else { GLOBAL_FUNCTION }, 0, 0, 0);
        }
        let mut exported_places = FxHashMap::default();
        for (i, (name, is, is_weak)) in self.exports.iter().enumerate() {
            let number = 1 + self.imports.len() + i;
            let (kind, size) = match is {
                Sym::Func(f) => (if *is_weak { WEAK_FUNCTION } else { GLOBAL_FUNCTION }, p.code[f.0 as usize].as_ref().map_or(0, |c| c.bytes.len()) as u64),
                Sym::Global(g) => {
                    exported_places.insert(*g, number as u64);
                    let g = &p.module.globals[*g];
                    (if *is_weak { WEAK_OBJECT } else { GLOBAL_OBJECT }, g.data.len() as u64 + g.zeroed)
                }
            };
            let address = addresses.of(*is);
            put_symbol(&mut image[at(symbols) + number * SYMBOL_SIZE..], *name, kind, section_at(address), address, size);
        }
        for (s, bytes) in [(texts, &self.texts), (hash, &self.hash), (versions, &self.versions), (needed, &self.needed_versions)] {
            image[at(s)..][..bytes.len()].copy_from_slice(bytes);
        }
        let mut out = vec![];
        for &(id, home, start) in plan.globals.homes.iter().filter(|g| g.1 != Home::Zeroed) {
            for &(offset, target, addend) in &p.module.globals[id].relocs {
                let place = homes[home as usize] + start + offset as u64;
                let symbol = match target {
                    Sym::Func(f) => self.of_import.get(&f).map(|i| *i as u64 + 1),
                    Sym::Global(g) => exported_places.get(&g).copied(),
                };
                let entry = match symbol {
                    Some(i) => [place, i << 32 | self.kinds.pointer, addend as u64],
                    None if self.lies_anywhere && !self.starts_with_rebase => [place, self.kinds.from_base, addresses.of(target).wrapping_add_signed(addend)],
                    None => continue,
                };
                out.extend(entry.map(u64::to_le_bytes).concat());
            }
        }
        for (place, to) in addresses_in_pools(p, &plan.text).filter(|_| !self.starts_with_rebase) {
            out.extend([homes[Home::Rebased as usize] + place, self.kinds.from_base, addresses.text + to].map(u64::to_le_bytes).concat());
        }
        for i in 0..self.imports.len() as u64 {
            out.extend([slots + i * SLOT_SIZE, (i + 1) << 32 | self.kinds.slot, 0].map(u64::to_le_bytes).concat());
        }
        let last = match self.last {
            LastSlot::None => None,
            LastSlot::PlaceOfThread => Some((self.kinds.from_thread, 0)),
            LastSlot::AsksForThread => Some((self.kinds.asks_for_thread, 0)),
        };
        if let Some((kind, value)) = last {
            out.extend([self.last_slot(slots), kind, value].map(u64::to_le_bytes).concat());
        }
        assert_eq!(out.len() as u64, relocations.size);
        image[at(relocations)..][..out.len()].copy_from_slice(&out);
    }

    pub fn dynamic(&self, p: &Program<'_>, plan: &Plan<'_>, addresses: &Addresses, placed: &[Section]) -> Vec<u8> {
        let [symbols, texts, hash, versions, needed, relocations] = placed else { unreachable!() };
        let mut all = self.entries.clone();
        if !self.hash.is_empty() {
            all.push((DT_GNU_HASH, hash.address));
        }
        all.extend([(DT_STRTAB, texts.address), (DT_SYMTAB, symbols.address), (DT_STRSZ, texts.size), (DT_SYMENT, SYMBOL_SIZE as u64)]);
        all.extend([(DT_RELA, relocations.address), (DT_RELASZ, relocations.size), (DT_RELAENT, RELOCATION_SIZE as u64)]);
        if !self.needed_versions.is_empty() {
            all.extend([(DT_VERSYM, versions.address), (DT_VERNEED, needed.address), (DT_VERNEEDNUM, self.files_with_versions as u64)]);
        }
        for (id, ..) in &plan.globals.homes {
            let g = &p.module.globals[*id];
            let [start, size] = match OwnPlace::read(&g.name).map(|own| own.section) {
                Some(AT_LOAD) => [DT_INIT_ARRAY, DT_INIT_ARRAYSZ],
                Some(AT_UNLOAD) => [DT_FINI_ARRAY, DT_FINI_ARRAYSZ],
                _ => continue,
            };
            all.extend([(start, addresses.of(Sym::Global(*id))), (size, g.data.len() as u64)]);
        }
        if self.form == Form::Hosted {
            all.push((DT_DEBUG, 0));
        }
        all.extend(start::runs_when_loaded(p.target).map(|at| (DT_INIT, addresses.text + at)));
        all.push((DT_FLAGS, BIND_NOW | if self.form == Form::Library && self.last == LastSlot::PlaceOfThread { STATIC_TLS } else { 0 }));
        all.push((DT_FLAGS_1, NOW | if self.form == Form::Hosted && self.lies_anywhere { PIE } else { 0 }));
        let mut out: Vec<u8> = all.iter().flat_map(|e| [e.0, e.1].map(u64::to_le_bytes).concat()).collect();
        assert!(out.len() as u64 + ENTRY_SIZE as u64 <= self.dynamic_size());
        out.resize(self.dynamic_size() as usize, 0);
        out
    }
}
