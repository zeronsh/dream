use dream_base::FxHashMap;

#[derive(Clone, Debug, Default)]
pub struct Rodata {
    pub bytes: Vec<u8>,
    pub align: u32,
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
        self.seen.insert(data.to_vec(), off);
        off
    }
}
