import re

LISTED = '''trait Listed {
    fn made(n: usize) -> Self needs Alloc
    fn total(self) -> usize
    fn count(self) -> usize
    fn add(mut self, b: u8) needs Alloc
}
impl Listed for Vec<u8> {
    fn made(n: usize) -> Vec<u8> needs Alloc { list(n) }
    fn total(self) -> usize { sum(self) }
    fn count(self) -> usize { self.len }
    fn add(mut self, b: u8) needs Alloc { self.push(b) }
}
struct TwoOf<L> { a: String, l: L }
struct DeepOf<L> { a: TwoOf<L>, b: TwoOf<L>, n: usize }
fn two_of<L: Listed>(n: usize) -> TwoOf<L> needs Alloc { TwoOf { a: text(n), l: L.made(n) } }
fn deep_of<L: Listed>(n: usize) -> DeepOf<L> needs Alloc { DeepOf { a: two_of<L>(n), b: two_of<L>(n + 1), n: n } }
fn total<L: Listed>(l: L) -> usize { l.total() }
@noinline
fn eats_any<L: Listed>(move v: L) -> usize { v.total() }
@noinline
fn eats_two_any<L: Listed>(move v: TwoOf<L>) -> usize { v.l.total() + v.a.len }
@noinline
fn eats_deep_any<L: Listed>(move v: DeepOf<L>) -> usize { v.a.l.total() + v.b.a.len }
fn more_any<L: Listed>(mut v: L) -> usize needs Alloc { for i in 0..20usize { v.add(i as u8) }; v.count() }
@noinline
fn another_any<L: Listed>(mut v: L) -> usize needs Alloc { let n = v.count(); v = L.made(n + 1); v.count() }
@noinline
fn another_two_any<L: Listed>(mut v: TwoOf<L>) -> usize needs Alloc { let n = v.a.len; v = two_of<L>(n + 1); n }
'''
OF, ITS = '<L: Listed>', '<Vec<u8>>'
ANY = (
    (r'\blist\(', 'L.made('), (r'\bsum\(', 'total('), (r'\b(eats|eats_two|eats_deep|eats_box|more|another|another_two)\(', r'\1_any('), (r'\btwo\(', 'two_of<L>('), (r'\bdeep\(', 'deep_of<L>('),
    (r'\b(Option|Box)<Two>', r'\1<TwoOf<L>>'), (r'\bTwo\b(?!<)', 'TwoOf'), (r'\bVec<u8>', 'L'), (r'\.push\((\d+)\)', r'.add(\1)'),
)


def over_any(text):
    for what, by in ANY:
        text = re.sub(what, by, text)
    return text
