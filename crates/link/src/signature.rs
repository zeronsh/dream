use dream_base::sha256::{Digest, sha256};
use dream_base::par::par_map;

const PAGE_LOG2: u32 = 14;
const PAGES_AT_ONCE: usize = 4;
const SUPER_BLOB: u32 = 0xfade_0cc0;
const CODE_DIRECTORY: u32 = 0xfade_0c02;
const VERSION: u32 = 0x2_0400;
const REQUIREMENTS: u32 = 0xfade_0c01;
const AD_HOC: u32 = 0x2;
const BY_THE_LINKER: u32 = 0x2_0000;
const SHA256: u8 = 2;
const MAIN_BINARY: u64 = 1;
const SLOT_OF_REQUIREMENTS: u32 = 2;
const SUPER_HEADER: usize = 12;
const PLACE_OF_BLOB: usize = 8;
const DIRECTORY_HEADER: usize = 88;
const IDENTIFIER: &str = "dream-program";
pub const UUID_SIZE: usize = 16;

#[derive(Clone, Debug)]
pub struct Seal {
    pub identifier: String,
    pub description: Digest,
    pub resources: Digest,
}

fn no_requirements() -> Vec<u8> {
    [REQUIREMENTS, SUPER_HEADER as u32, 0].map(u32::to_be_bytes).concat()
}
fn first_blob(seal: Option<&Seal>) -> usize {
    SUPER_HEADER + PLACE_OF_BLOB * if seal.is_some() { 2 } else { 1 }
}
fn slots_before(seal: Option<&Seal>) -> Vec<Digest> {
    seal.map_or(vec![], |s| vec![s.resources, sha256(&no_requirements()), s.description])
}
fn identifier(seal: Option<&Seal>) -> &str {
    seal.map_or(IDENTIFIER, |s| &s.identifier)
}
fn directory_size(signed: usize, seal: Option<&Seal>) -> usize {
    DIRECTORY_HEADER + identifier(seal).len() + 1 + (slots_before(seal).len() + pages(signed)) * size_of::<Digest>()
}

fn pages(signed: usize) -> usize {
    signed.div_ceil(1 << PAGE_LOG2)
}

pub fn size(signed: usize, seal: Option<&Seal>) -> usize {
    first_blob(seal) + directory_size(signed, seal) + if seal.is_some() { SUPER_HEADER } else { 0 }
}

pub fn sign(image: &mut [u8], signed: usize, text_segment: u64, uuid: usize, is_program: bool, seal: Option<&Seal>) {
    let page = |image: &[u8], i: usize| sha256(&image[i << PAGE_LOG2..signed.min((i + 1) << PAGE_LOG2)]);
    let count = pages(signed);
    let mut digests: Vec<Digest> = par_map(count.div_ceil(PAGES_AT_ONCE), 1, |i| (i * PAGES_AT_ONCE..count.min((i + 1) * PAGES_AT_ONCE)).map(|i| page(image, i)).collect::<Vec<_>>()).concat();
    let content = sha256(digests.as_flattened());
    image[uuid..][..UUID_SIZE].copy_from_slice(&content[..UUID_SIZE]);
    image[uuid + 6] = image[uuid + 6] & 0x0f | 0x50;
    image[uuid + 8] = image[uuid + 8] & 0x3f | 0x80;
    let page_of_uuid = uuid >> PAGE_LOG2;
    digests[page_of_uuid] = page(image, page_of_uuid);

    let total = size(signed, seal);
    let before = slots_before(seal);
    let first_digest = DIRECTORY_HEADER + identifier(seal).len() + 1 + before.len() * size_of::<Digest>();
    let (directory, directory_size) = (first_blob(seal), directory_size(signed, seal));
    let mut out = Vec::with_capacity(total);
    out.extend([SUPER_BLOB, total as u32, 1 + seal.is_some() as u32, 0, directory as u32].map(u32::to_be_bytes).concat());
    if seal.is_some() {
        out.extend([SLOT_OF_REQUIREMENTS, (directory + directory_size) as u32].map(u32::to_be_bytes).concat());
    }
    let flags = if seal.is_some() { AD_HOC } else { AD_HOC | BY_THE_LINKER };
    let numbers = [CODE_DIRECTORY, directory_size as u32, VERSION, flags, first_digest as u32, DIRECTORY_HEADER as u32, before.len() as u32, count as u32, signed as u32];
    out.extend(numbers.map(u32::to_be_bytes).concat());
    out.extend([size_of::<Digest>() as u8, SHA256, 0, PAGE_LOG2 as u8]);
    out.extend([0u32; 4].map(u32::to_be_bytes).concat());
    out.extend([0, 0, text_segment, if is_program { MAIN_BINARY } else { 0 }].map(u64::to_be_bytes).concat());
    assert_eq!(out.len(), directory + DIRECTORY_HEADER);
    out.extend(identifier(seal).as_bytes());
    out.push(0);
    out.extend(before.as_flattened());
    out.extend(digests.as_flattened());
    if seal.is_some() {
        out.extend(no_requirements());
    }
    image[signed..][..total].copy_from_slice(&out);
}
