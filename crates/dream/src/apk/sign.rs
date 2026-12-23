use super::p256::{Key, Scalar};
use super::zip::Zip;
use dream_link::sha256;

const PIECE: usize = 1 << 20;
const ECDSA_WITH_SHA256: u32 = 0x0201;
const SCHEME: u32 = 0x7109_871a;
const PADDING: u32 = 0x4272_6577;
const PAGE: usize = 4096;
const MAGIC: &[u8; 16] = b"APK Sig Block 42";

const SEQUENCE: u8 = 0x30;
const SET: u8 = 0x31;
const NUMBER: u8 = 2;
const BITS: u8 = 3;
const NAMED: u8 = 6;
const TEXT: u8 = 12;
const TIME: u8 = 23;
const VERSION_OF_CERTIFICATE: u8 = 0xa0;
const COMMON_NAME: &[u8] = &[0x55, 4, 3];
const PUBLIC_KEY: &[u8] = &[0x2a, 0x86, 0x48, 0xce, 0x3d, 2, 1];
const CURVE: &[u8] = &[0x2a, 0x86, 0x48, 0xce, 0x3d, 3, 1, 7];
const SIGNED_WITH: &[u8] = &[0x2a, 0x86, 0x48, 0xce, 0x3d, 4, 3, 2];
const OWNER: &str = "Dream debug key";
const SINCE: &str = "200101000000Z";
const UNTIL: &str = "491231235959Z";

fn der(kind: u8, parts: &[&[u8]]) -> Vec<u8> {
    let size: usize = parts.iter().map(|p| p.len()).sum();
    let mut out = vec![kind];
    match size {
        0..0x80 => out.push(size as u8),
        0x80..0x100 => out.extend([0x81, size as u8]),
        _ => out.extend([0x82, (size >> 8) as u8, size as u8]),
    }
    parts.iter().for_each(|p| out.extend(*p));
    out
}
fn number(bytes: &[u8]) -> Vec<u8> {
    let from = bytes.iter().position(|b| *b != 0).unwrap_or(bytes.len() - 1);
    let sign: &[u8] = if bytes[from] >= 0x80 { &[0] } else { &[] };
    der(NUMBER, &[sign, &bytes[from..]])
}
fn bits(bytes: &[u8]) -> Vec<u8> {
    der(BITS, &[&[0], bytes])
}

pub fn signature(key: &Key, of: &[u8]) -> Vec<u8> {
    let (r, s): (Scalar, Scalar) = key.sign(&sha256(of));
    der(SEQUENCE, &[&number(&r), &number(&s)])
}

pub fn public_key(key: &Key) -> Vec<u8> {
    let kind = der(SEQUENCE, &[&der(NAMED, &[PUBLIC_KEY]), &der(NAMED, &[CURVE])]);
    der(SEQUENCE, &[&kind, &bits(&key.public())])
}

pub fn certificate(key: &Key) -> Vec<u8> {
    let algorithm = der(SEQUENCE, &[&der(NAMED, &[SIGNED_WITH])]);
    let owner = der(SEQUENCE, &[&der(SET, &[&der(SEQUENCE, &[&der(NAMED, &[COMMON_NAME]), &der(TEXT, &[OWNER.as_bytes()])])])]);
    let lasts = der(SEQUENCE, &[&der(TIME, &[SINCE.as_bytes()]), &der(TIME, &[UNTIL.as_bytes()])]);
    let third = der(VERSION_OF_CERTIFICATE, &[&number(&[2])]);
    let what = der(SEQUENCE, &[&third, &number(&[1]), &algorithm, &owner, &lasts, &owner, &public_key(key)]);
    der(SEQUENCE, &[&what, &algorithm, &bits(&signature(key, &what))])
}

fn sized(parts: &[&[u8]]) -> Vec<u8> {
    let mut out = (parts.iter().map(|p| p.len()).sum::<usize>() as u32).to_le_bytes().to_vec();
    parts.iter().for_each(|p| out.extend(*p));
    out
}
fn digest_of(sections: [&[u8]; 3]) -> [u8; 32] {
    let pieces: Vec<[u8; 32]> = sections.iter().flat_map(|s| s.chunks(PIECE)).map(|c| sha256(&[&[0xa5][..], &(c.len() as u32).to_le_bytes(), c].concat())).collect();
    sha256(&[&[0x5a][..], &(pieces.len() as u32).to_le_bytes(), pieces.as_flattened()].concat())
}

fn pair(id: u32, value: &[u8]) -> Vec<u8> {
    [&(value.len() as u64 + 4).to_le_bytes()[..], &id.to_le_bytes(), value].concat()
}

pub fn sealed(zip: &Zip, key: &Key) -> Result<Vec<u8>, String> {
    let digest = digest_of([&zip.files, &zip.directory, &zip.end(zip.files.len())?]);
    let algorithm = ECDSA_WITH_SHA256.to_le_bytes();
    let digests = sized(&[&sized(&[&algorithm, &sized(&[&digest])])]);
    let certificates = sized(&[&sized(&[&certificate(key)])]);
    let signed = [digests, certificates, sized(&[])].concat();
    let signatures = sized(&[&sized(&[&algorithm, &sized(&[&signature(key, &signed)])])]);
    let signer = [sized(&[&signed]), signatures, sized(&[&public_key(key)])].concat();
    let mut pairs = pair(SCHEME, &sized(&[&sized(&[&signer])]));
    let around = 8 + 8 + MAGIC.len();
    let bare = around + pairs.len() + 12;
    pairs.extend(pair(PADDING, &vec![0; bare.next_multiple_of(PAGE) - bare]));
    let size = (pairs.len() + 8 + MAGIC.len()) as u64;
    let block = [&size.to_le_bytes()[..], &pairs, &size.to_le_bytes(), MAGIC].concat();
    let end = zip.end(zip.files.len() + block.len())?;
    Ok([&zip.files[..], &block, &zip.directory, &end].concat())
}
