#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default, PartialOrd, Ord)]
pub struct Path(u64);

const LIMIT: u32 = 7;
const ANY: u8 = 0xff;
const FIRST_INDEX: u8 = 0xc0;
const SEALED: u64 = 1;
const INDEXED: u64 = 2;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Step {
    Field(u32),
    Index(Option<u64>),
}

impl Path {
    pub const ROOT: Path = Path(0);

    pub fn len(self) -> u32 {
        LIMIT + 1 - ((self.0 >> 8).trailing_zeros() / 8 + 1).min(LIMIT + 1)
    }
    pub fn is_root(self) -> bool {
        self.0 >> 8 == 0
    }
    pub fn is_known(self) -> bool {
        self.0 & SEALED == 0
    }
    pub fn is_exact(self) -> bool {
        self.0 & (SEALED | INDEXED) == 0
    }
    #[inline]
    pub fn push(self, step: Step) -> Path {
        let n = self.len();
        let code = match step {
            Step::Field(f) if f + 1 < FIRST_INDEX as u32 => f as u8 + 1,
            Step::Field(_) => return Path(self.0 | SEALED),
            Step::Index(Some(i)) if i < (ANY - FIRST_INDEX) as u64 => FIRST_INDEX + i as u8,
            Step::Index(_) => ANY,
        };
        if n == LIMIT || self.0 & SEALED != 0 {
            return Path(self.0 | SEALED);
        }
        Path(self.0 | (code as u64) << (56 - 8 * n) | if code >= FIRST_INDEX { INDEXED } else { 0 })
    }
    fn at(self, i: u32) -> u8 {
        (self.0 >> (56 - 8 * i)) as u8
    }
    #[inline]
    pub fn overlaps(self, o: Path) -> bool {
        self.agrees(o, self.len().min(o.len()))
    }
    #[inline]
    pub fn covers(self, o: Path) -> bool {
        self.len() <= o.len() && self.is_exact() && self.agrees(o, self.len())
    }
    #[inline]
    fn agrees(self, o: Path, n: u32) -> bool {
        if n == 0 {
            return true;
        }
        if (self.0 | o.0) & INDEXED == 0 {
            return (self.0 ^ o.0) >> (64 - 8 * n) == 0;
        }
        (0..n).all(|i| {
            let (a, b) = (self.at(i), o.at(i));
            a == b || (a == ANY && b >= FIRST_INDEX) || (b == ANY && a >= FIRST_INDEX)
        })
    }
    pub fn steps(self) -> impl Iterator<Item = Step> {
        (0..self.len()).map(move |i| match self.at(i) {
            ANY => Step::Index(None),
            c if c >= FIRST_INDEX => Step::Index(Some((c - FIRST_INDEX) as u64)),
            c => Step::Field(c as u32 - 1),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn path(steps: &[Step]) -> Path {
        steps.iter().fold(Path::ROOT, |p, s| p.push(*s))
    }
    use Step::*;
    #[test]
    fn overlap() {
        let (a, ab, ac) = (path(&[Field(0)]), path(&[Field(0), Field(1)]), path(&[Field(0), Field(2)]));
        assert!(Path::ROOT.overlaps(a) && a.overlaps(ab) && ab.overlaps(a) && !ab.overlaps(ac));
        assert!(a.covers(ab) && !ab.covers(a) && Path::ROOT.covers(ac));
        assert_eq!(ab.len(), 2);
        assert_eq!(ab.steps().collect::<Vec<_>>(), [Field(0), Field(1)]);
        let (any, one, two) = (path(&[Index(None)]), path(&[Index(Some(1))]), path(&[Index(Some(2))]));
        assert!(any.overlaps(one) && two.overlaps(any) && !one.overlaps(two) && !any.covers(one));
        assert!(!path(&[Index(None), Field(0)]).overlaps(path(&[Index(Some(4)), Field(1)])));
        assert!(path(&[Index(Some(1000))]).overlaps(one));
    }
    #[test]
    fn sealed_paths_only_get_wider() {
        let deep = path(&[Field(0); 7]);
        assert_eq!(deep.len(), 7);
        let more = deep.push(Field(3));
        assert!(more.overlaps(deep.push(Field(4))) && !more.is_exact());
        let big = path(&[Field(1), Field(4000), Field(2)]);
        assert!(big.overlaps(path(&[Field(1), Field(7)])) && !big.covers(path(&[Field(1), Field(7)])));
    }
}
