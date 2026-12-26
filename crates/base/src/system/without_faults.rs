pub(crate) fn watch(_: &[(usize, usize)]) -> bool {
    false
}
pub(crate) fn allow(_: usize, _: usize) -> bool {
    false
}

pub(crate) struct Faults;
impl Faults {
    pub fn within(_: &[(usize, usize)], _: bool) -> Option<Faults> {
        None
    }
    pub fn fill(&self, _: *mut u8, _: &[u8]) -> bool {
        false
    }
    pub fn hand_down(_: &[(usize, usize)]) -> bool {
        true
    }
}
