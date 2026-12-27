use dream_base::FxHashMap;

#[derive(Clone, Debug, Default)]
pub struct Rodata {
    pub bytes: Vec<u8>,
    pub align: u32,
    pub places: Vec<(u32, u32)>,
    seen: FxHashMap<Vec<u8>, u32>,
}
impl Rodata {
    pub fn add(&mut self, data: &[u8]) -> u32 {
        if let Some(&o) = self.seen.get(data) {
            return o;
        }
        let align = data.len().next_power_of_two().min(64);
        self.align = self.align.max(align as u32);
        self.bytes.resize(self.bytes.len().next_multiple_of(align), 0);
        let off = self.bytes.len() as u32;
        self.bytes.extend_from_slice(data);
        self.places.push((off, data.len() as u32));
        self.seen.insert(data.to_vec(), off);
        off
    }
    pub fn place(&self, off: u32) -> usize {
        self.places.partition_point(|p| p.0 <= off) - 1
    }
    pub fn at(&self, place: usize) -> &[u8] {
        let (off, len) = self.places[place];
        &self.bytes[off as usize..][..len as usize]
    }
}
