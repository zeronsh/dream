use crate::sha256::{Digest, sha256};
use dream_base::par::par_map;

const PAGE_LOG2: u32 = 14;
const PAGES_AT_ONCE: usize = 4;
const SUPER_BLOB: u32 = 0xfade_0cc0;
const CODE_DIRECTORY: u32 = 0xfade_0c02;
const VERSION: u32 = 0x2_0400;
const AD_HOC_BY_THE_LINKER: u32 = 0x2_0002;
const SHA256: u8 = 2;
const MAIN_BINARY: u64 = 1;
const BLOB_HEADER: usize = 20;
const DIRECTORY_HEADER: usize = 88;
const IDENTIFIER: &[u8] = b"dream-program\0";
pub const UUID_SIZE: usize = 16;

fn pages(signed: usize) -> usize {
    signed.div_ceil(1 << PAGE_LOG2)
}

pub fn size(signed: usize) -> usize {
    BLOB_HEADER + DIRECTORY_HEADER + IDENTIFIER.len() + pages(signed) * size_of::<Digest>()
}

pub fn sign(image: &mut [u8], signed: usize, text_segment: u64, uuid: usize, is_program: bool) {
    let page = |image: &[u8], i: usize| sha256(&image[i << PAGE_LOG2..signed.min((i + 1) << PAGE_LOG2)]);
    let count = pages(signed);
    let mut digests: Vec<Digest> = par_map(count.div_ceil(PAGES_AT_ONCE), 1, |i| (i * PAGES_AT_ONCE..count.min((i + 1) * PAGES_AT_ONCE)).map(|i| page(image, i)).collect::<Vec<_>>()).concat();
    let content = sha256(digests.as_flattened());
    image[uuid..][..UUID_SIZE].copy_from_slice(&content[..UUID_SIZE]);
    image[uuid + 6] = image[uuid + 6] & 0x0f | 0x50;
    image[uuid + 8] = image[uuid + 8] & 0x3f | 0x80;
    let page_of_uuid = uuid >> PAGE_LOG2;
    digests[page_of_uuid] = page(image, page_of_uuid);

    let total = size(signed);
    let first_digest = DIRECTORY_HEADER + IDENTIFIER.len();
    let mut out = Vec::with_capacity(total);
    out.extend([SUPER_BLOB, total as u32, 1, 0, BLOB_HEADER as u32].map(u32::to_be_bytes).concat());
    let numbers = [CODE_DIRECTORY, (total - BLOB_HEADER) as u32, VERSION, AD_HOC_BY_THE_LINKER, first_digest as u32, DIRECTORY_HEADER as u32, 0, count as u32, signed as u32];
    out.extend(numbers.map(u32::to_be_bytes).concat());
    out.extend([size_of::<Digest>() as u8, SHA256, 0, PAGE_LOG2 as u8]);
    out.extend([0u32; 4].map(u32::to_be_bytes).concat());
    out.extend([0, 0, text_segment, if is_program { MAIN_BINARY } else { 0 }].map(u64::to_be_bytes).concat());
    assert_eq!(out.len(), BLOB_HEADER + DIRECTORY_HEADER);
    out.extend(IDENTIFIER);
    out.extend(digests.as_flattened());
    image[signed..][..total].copy_from_slice(&out);
}
