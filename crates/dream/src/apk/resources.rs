use std::collections::HashMap;

const POOL: u16 = 1;
const TABLE: u16 = 2;
const PACKAGE: u16 = 0x200;
const TYPE: u16 = 0x201;
const SPECIFICATION: u16 = 0x202;
const IN_UTF8: u32 = 0x100;
const TEXT: u32 = 3;
pub const OWN: u32 = 0x7f;
const NAME_OF_PACKAGE: usize = 128;
const CONFIGURATION: usize = 64;
const DENSITY: usize = 14;
const ANY_DENSITY: u16 = 0xffff;

pub struct Chunk(Vec<u8>);
impl Chunk {
    pub fn new(kind: u16) -> Chunk {
        let mut c = Chunk(kind.to_le_bytes().to_vec());
        c.0.extend([0; 6]);
        c
    }
    pub fn bytes(&mut self, all: &[u8]) {
        self.0.extend(all);
    }
    pub fn words(&mut self, all: &[u32]) {
        all.iter().for_each(|w| self.0.extend(w.to_le_bytes()));
    }
    pub fn head_ends(&mut self) {
        let size = self.0.len() as u16;
        self.0[2..4].copy_from_slice(&size.to_le_bytes());
    }
    pub fn end(mut self) -> Vec<u8> {
        self.0.resize(self.0.len().next_multiple_of(4), 0);
        let size = self.0.len() as u32;
        self.0[4..8].copy_from_slice(&size.to_le_bytes());
        self.0
    }
}

#[derive(Default)]
pub struct Texts {
    all: Vec<String>,
    of_text: HashMap<String, u32>,
    ids: Vec<u32>,
}

impl Texts {
    pub fn with_ids(names: Vec<(u32, String)>) -> Texts {
        let (ids, all) = names.into_iter().unzip();
        Texts { all, ids, ..Texts::default() }
    }
    pub fn of_id(&self, id: u32) -> u32 {
        self.ids.iter().position(|i| *i == id).expect("every attribute is known by its number") as u32
    }
    pub fn of(&mut self, text: &str) -> u32 {
        if let Some(at) = self.of_text.get(text) {
            return *at;
        }
        let at = self.all.len() as u32;
        self.all.push(text.into());
        self.of_text.insert(text.into(), at);
        at
    }
    pub fn pool(&self) -> Vec<u8> {
        let mut data = vec![];
        let mut places = vec![];
        let put_length = |data: &mut Vec<u8>, n: usize| {
            if n >= 0x80 {
                data.push((n >> 8) as u8 | 0x80);
            }
            data.push(n as u8);
        };
        for text in &self.all {
            places.push(data.len() as u32);
            put_length(&mut data, text.encode_utf16().count());
            put_length(&mut data, text.len());
            data.extend(text.as_bytes());
            data.push(0);
        }
        let mut c = Chunk::new(POOL);
        let count = self.all.len() as u32;
        c.words(&[count, 0, IN_UTF8, 28 + 4 * count, 0]);
        c.head_ends();
        c.words(&places);
        c.bytes(&data);
        c.end()
    }
}

pub struct Kind<'a> {
    pub name: &'a str,
    pub has_no_density: bool,
    pub files: Vec<(&'a str, &'a str)>,
}

pub fn number(kind: usize, entry: usize) -> u32 {
    OWN << 24 | (kind as u32 + 1) << 16 | entry as u32
}

pub fn table(package: &str, kinds: &[Kind<'_>]) -> Vec<u8> {
    let (mut values, mut types, mut keys) = (Texts::default(), Texts::default(), Texts::default());
    let mut body = vec![];
    for (i, kind) in kinds.iter().enumerate() {
        types.of(kind.name);
        let count = kind.files.len() as u32;
        let number = i as u32 + 1;
        let mut c = Chunk::new(SPECIFICATION);
        c.words(&[number, count]);
        c.head_ends();
        c.words(&vec![0; count as usize]);
        body.extend(c.end());
        let mut c = Chunk::new(TYPE);
        let head = 8 + 12 + CONFIGURATION as u32;
        c.words(&[number, count, head + 4 * count]);
        let mut configuration = [0u8; CONFIGURATION];
        configuration[0] = CONFIGURATION as u8;
        if kind.has_no_density {
            configuration[DENSITY..DENSITY + 2].copy_from_slice(&ANY_DENSITY.to_le_bytes());
        }
        c.bytes(&configuration);
        c.head_ends();
        c.words(&(0..count).map(|k| 16 * k).collect::<Vec<u32>>());
        for (name, file) in &kind.files {
            c.words(&[8, keys.of(name), 8 | TEXT << 24, values.of(file)]);
        }
        body.extend(c.end());
    }
    let mut name: Vec<u16> = package.encode_utf16().take(NAME_OF_PACKAGE - 1).collect();
    name.resize(NAME_OF_PACKAGE, 0);
    let (types, keys) = (types.pool(), keys.pool());
    let head = 8 + 4 + 2 * NAME_OF_PACKAGE as u32 + 20;
    let mut p = Chunk::new(PACKAGE);
    p.words(&[OWN]);
    name.iter().for_each(|c| p.bytes(&c.to_le_bytes()));
    p.words(&[head, 0, head + types.len() as u32, 0, 0]);
    p.head_ends();
    [types, keys, body].iter().for_each(|b| p.bytes(b));
    let mut t = Chunk::new(TABLE);
    t.words(&[1]);
    t.head_ends();
    t.bytes(&values.pool());
    t.bytes(&p.end());
    t.end()
}
