use crate::Program;
use crate::dynamic::{DT_FLAGS_1, DT_RELA, DT_RELAENT, DT_RELASZ, NOW, PIE, RELOCATION_SIZE, kinds};
use crate::elf::Section;
use crate::image::{Addresses, Home, Plan, addresses_in_pools};
use dream_ir::Sym;

const DT_RELRSZ: u64 = 35;
const DT_RELR: u64 = 36;
const DT_RELRENT: u64 = 37;
const WORD: u64 = 8;
const PLACES_OF_BITS: u64 = 63;

pub struct RebasedWords {
    pub words: Vec<Word>,
    pub singles: Vec<(Home, u64, Sym, i64)>,
}

pub enum Word {
    Place(Home, u64),
    Next(u64),
}

impl RebasedWords {
    pub fn new(p: &Program<'_>, plan: &Plan<'_>, is_of_loader: impl Fn(Sym) -> bool) -> RebasedWords {
        let (mut words, mut singles) = (vec![], vec![]);
        for home in [Home::Rebased, Home::Writable] {
            let mut places: Vec<u64> = if home == Home::Rebased { addresses_in_pools(p, &plan.text).map(|a| a.0).collect() } else { vec![] };
            for &(id, _, start) in plan.globals.homes.iter().filter(|g| g.1 == home) {
                for &(offset, target, addend) in p.module.globals[id].relocs.iter().filter(|r| !is_of_loader(r.1)) {
                    let place = start + offset as u64;
                    if place % 2 == 0 { places.push(place) } else { singles.push((home, place, target, addend)) }
                }
            }
            places.sort_unstable();
            let mut rest = &places[..];
            while let [first, after @ ..] = rest {
                words.push(Word::Place(home, *first));
                rest = after;
                let mut from = first + WORD;
                loop {
                    let mut bits = 0;
                    while let [next, after @ ..] = rest
                        && next - from < PLACES_OF_BITS * WORD
                        && (next - from) % WORD == 0
                    {
                        bits |= 1 << ((next - from) / WORD);
                        rest = after;
                    }
                    if bits == 0 {
                        break;
                    }
                    words.push(Word::Next(bits << 1 | 1));
                    from += PLACES_OF_BITS * WORD;
                }
            }
        }
        RebasedWords { words, singles }
    }

    pub fn dynamic(&self, [words, singles]: [Section; 2]) -> Vec<u8> {
        let mut all = vec![];
        if !self.words.is_empty() {
            all.extend([(DT_RELR, words.address), (DT_RELRSZ, words.size), (DT_RELRENT, WORD)]);
        }
        if !self.singles.is_empty() {
            all.extend([(DT_RELA, singles.address), (DT_RELASZ, singles.size), (DT_RELAENT, RELOCATION_SIZE as u64)]);
        }
        all.extend([(DT_FLAGS_1, NOW | PIE), (0, 0)]);
        all.iter().flat_map(|e| [e.0, e.1].map(u64::to_le_bytes).concat()).collect()
    }

    pub fn put(&self, p: &Program<'_>, addresses: &Addresses, homes: [u64; 4], [words, singles]: [&Section; 2], image: &mut [u8]) {
        let mut out = vec![];
        for w in &self.words {
            out.extend(match w {
                Word::Place(home, at) => homes[*home as usize] + at,
                Word::Next(bits) => *bits,
            }.to_le_bytes());
        }
        image[words.offset as usize..][..out.len()].copy_from_slice(&out);
        out.clear();
        for (home, at, target, addend) in &self.singles {
            let entry = [homes[*home as usize] + at, kinds(p.target.arch).from_base, addresses.of(*target).wrapping_add_signed(*addend)];
            out.extend(entry.map(u64::to_le_bytes).concat());
        }
        image[singles.offset as usize..][..out.len()].copy_from_slice(&out);
    }
}
