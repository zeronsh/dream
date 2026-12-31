#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default, PartialOrd, Ord)]
pub struct Path(u64);

const LIMIT: u32 = 7;
const ANY: u8 = 0xff;
const FIRST_INDEX: u8 = 0xc0;
const FAR: u8 = FIRST_INDEX - 1;
const DIGITS: u32 = FAR as u32 - 1;
const FARTHEST: u32 = DIGITS + DIGITS * DIGITS;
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
            Step::Field(f) if f < DIGITS => f as u8 + 1,
            Step::Field(f) => return self.push_far(f, n),
            Step::Index(Some(i)) if i < (ANY - FIRST_INDEX) as u64 => FIRST_INDEX + i as u8,
            Step::Index(_) => ANY,
        };
        if n == LIMIT || self.0 & SEALED != 0 {
            return Path(self.0 | SEALED);
        }
        Path(self.0 | (code as u64) << (56 - 8 * n) | if code >= FIRST_INDEX { INDEXED } else { 0 })
    }
    #[cold]
    fn push_far(self, f: u32, n: u32) -> Path {
        if f >= FARTHEST || n + 3 > LIMIT || self.0 & SEALED != 0 {
            return Path(self.0 | SEALED);
        }
        let f = f - DIGITS;
        let code = (FAR as u64) << 16 | (f as u64 / DIGITS as u64 + 1) << 8 | (f % DIGITS + 1) as u64;
        Path(self.0 | code << (40 - 8 * n))
    }
    pub fn past_the_element(self) -> Path {
        let mut p = self;
        for i in (0..self.len()).rev().take_while(|i| self.at(*i) >= FIRST_INDEX) {
            p.0 |= (ANY as u64) << (56 - 8 * i);
        }
        p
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
        let mut i = 0;
        std::iter::from_fn(move || {
            let code = (i < self.len()).then(|| self.at(i))?;
            i += 1;
            Some(match code {
                ANY => Step::Index(None),
                c if c >= FIRST_INDEX => Step::Index(Some((c - FIRST_INDEX) as u64)),
                FAR => {
                    i += 2;
                    Step::Field(DIGITS + (self.at(i - 2) as u32 - 1) * DIGITS + self.at(i - 1) as u32 - 1)
                }
                c => Step::Field(c as u32 - 1),
            })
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
        let big = path(&[Field(1), Field(40_000), Field(2)]);
        assert!(big.overlaps(path(&[Field(1), Field(7)])) && !big.covers(path(&[Field(1), Field(7)])));
    }
    #[test]
    fn paths_are_told_apart_as_the_steps_they_stand_for() {
        let fields = [0, 1, 188, 189, 190, 191, 192, 193, 379, 380, 381, 4000, 36_289, 36_290, 1 << 20];
        let steps: Vec<Step> = fields.into_iter().map(Field).chain([None, Some(0), Some(1), Some(62), Some(63), Some(400)].map(Index)).collect();
        let mut seed = 7u64;
        let mut next = |n: usize| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (seed >> 33) as usize % n
        };
        let seen = |s: &Step| if let Index(Some(63..)) = s { Index(None) } else { *s };
        let alike = |a: &Step, b: &Step| a == b || matches!((a, b), (Index(None), Index(_)) | (Index(_), Index(None)));
        let mut told_apart = 0;
        for _ in 0..200_000 {
            let whole: Vec<Step> = (0..next(5)).map(|_| steps[next(steps.len())]).collect();
            let mut other = whole[..next(whole.len() + 1)].to_vec();
            (0..next(3)).for_each(|_| other.push(steps[next(steps.len())]));
            let (a, b) = (path(&whole), path(&other));
            for (p, s) in [(a, &whole), (b, &other)] {
                let shown: Vec<Step> = p.steps().collect();
                assert!(s.iter().map(seen).collect::<Vec<_>>().starts_with(&shown) && (shown.len() == s.len()) == p.is_known(), "{s:?} {shown:?}");
            }
            let (x, y): (Vec<Step>, Vec<Step>) = (a.steps().collect(), b.steps().collect());
            assert_eq!(a.overlaps(b), x.iter().zip(&y).all(|(a, b)| alike(a, b)), "{whole:?} {other:?}");
            assert_eq!(a.covers(b), a.is_exact() && x.len() <= y.len() && x.iter().zip(&y).all(|(a, b)| a == b), "{whole:?} {other:?}");
            told_apart += !a.overlaps(b) as usize;
        }
        assert!(told_apart > 10_000);
    }
}
