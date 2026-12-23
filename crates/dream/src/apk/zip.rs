const LOCAL: u32 = 0x0403_4b50;
const CENTRAL: u32 = 0x0201_4b50;
const END: u32 = 0x0605_4b50;
const VERSION: u16 = 10;
const NAMES_ARE_UTF8: u16 = 0x0800;
const FIRST_DAY: u16 = 1 << 5 | 1;
const SIZE_OF_LOCAL: usize = 30;
const ALIGNED: u16 = 0xd935;
const LEAST_EXTRA: usize = 6;

pub struct File<'a> {
    pub name: &'a str,
    pub bytes: &'a [u8],
    pub alignment: usize,
}

pub struct Zip {
    pub files: Vec<u8>,
    pub directory: Vec<u8>,
    count: u16,
}

fn checksum(bytes: &[u8]) -> u32 {
    const TABLE: [u32; 256] = {
        let mut all = [0; 256];
        let mut i = 0;
        while i < 256 {
            let mut c = i as u32;
            let mut k = 0;
            while k < 8 {
                c = if c & 1 != 0 { 0xedb8_8320 ^ c >> 1 } else { c >> 1 };
                k += 1;
            }
            all[i] = c;
            i += 1;
        }
        all
    };
    !bytes.iter().fold(!0, |c, b| TABLE[(c as u8 ^ b) as usize] ^ c >> 8)
}

fn put16(out: &mut Vec<u8>, values: &[u16]) {
    values.iter().for_each(|v| out.extend(v.to_le_bytes()));
}
fn put32(out: &mut Vec<u8>, values: &[u32]) {
    values.iter().for_each(|v| out.extend(v.to_le_bytes()));
}

impl Zip {
    pub fn of(all: &[File<'_>]) -> Result<Zip, String> {
        let mut zip = Zip { files: vec![], directory: vec![], count: all.len() as u16 };
        for f in all {
            zip.add(f)?;
        }
        Ok(zip)
    }
    fn add(&mut self, f: &File<'_>) -> Result<(), String> {
        let start = self.files.len();
        let (Ok(at), Ok(size)) = (u32::try_from(start), u32::try_from(f.bytes.len())) else { return Err("a package of Android holds at most 4 GB".into()) };
        let bare = start + SIZE_OF_LOCAL + f.name.len();
        let extra = if bare.is_multiple_of(f.alignment) { 0 } else { (bare + LEAST_EXTRA).next_multiple_of(f.alignment) - bare };
        let sum = checksum(f.bytes);
        put32(&mut self.files, &[LOCAL]);
        put16(&mut self.files, &[VERSION, NAMES_ARE_UTF8, 0, 0, FIRST_DAY]);
        put32(&mut self.files, &[sum, size, size]);
        put16(&mut self.files, &[f.name.len() as u16, extra as u16]);
        self.files.extend(f.name.as_bytes());
        if extra > 0 {
            put16(&mut self.files, &[ALIGNED, extra as u16 - 4, f.alignment as u16]);
            self.files.resize(bare + extra, 0);
        }
        self.files.extend(f.bytes);
        put32(&mut self.directory, &[CENTRAL]);
        put16(&mut self.directory, &[VERSION, VERSION, NAMES_ARE_UTF8, 0, 0, FIRST_DAY]);
        put32(&mut self.directory, &[sum, size, size]);
        put16(&mut self.directory, &[f.name.len() as u16, 0, 0, 0, 0]);
        put32(&mut self.directory, &[0, at]);
        self.directory.extend(f.name.as_bytes());
        Ok(())
    }
    pub fn end(&self, directory_at: usize) -> Result<Vec<u8>, String> {
        let at = u32::try_from(directory_at).map_err(|_| "a package of Android holds at most 4 GB")?;
        let mut out = vec![];
        put32(&mut out, &[END]);
        put16(&mut out, &[0, 0, self.count, self.count]);
        put32(&mut out, &[self.directory.len() as u32, at]);
        put16(&mut out, &[0]);
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn what_lies_in_a_package_is_aligned() {
        assert_eq!(checksum(b"123456789"), 0xcbf4_3926);
        for alignment in [1, 4, 16384] {
            for name in ["a", "ab", "lib/abc", "abcdefgh"] {
                let z = Zip::of(&[File { name: "x", bytes: b"12345", alignment: 1 }, File { name, bytes: b"here", alignment }]).unwrap();
                let at = z.files.windows(4).rposition(|w| w == b"here").unwrap();
                assert!(at.is_multiple_of(alignment), "{name} at {at}");
                let second = SIZE_OF_LOCAL + 1 + 5;
                let extra = u16::from_le_bytes([z.files[second + 28], z.files[second + 29]]) as usize;
                assert_eq!(at, second + SIZE_OF_LOCAL + name.len() + extra);
            }
        }
    }
}
