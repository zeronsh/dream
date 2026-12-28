import collections, concurrent.futures as cf, itertools, os, pathlib, random, re, subprocess, sys, tempfile
os.environ.setdefault('DREAM_VERIFY', '1')

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get('DREAM', str(ROOT / 'target/fastrel/dream'))
D = pathlib.Path(tempfile.gettempdir()) / 'generic_callers'
HEAD = '''use std.alloc.Heap
use std.vec.Vec
trait Takes { fn take(mut self, s: str); fn also(mut self, s: str) { self.take(s) } }
struct Page { seen: usize }
impl Takes for Page { fn take(mut self, s: str) { for b in s.bytes() { if b > 127 { panic("given back too early") }; self.seen += b as usize } } }
trait Shown {
    fn show<D: Takes>(self, mut to: D)
    fn width(self) -> usize
    fn twice<D: Takes>(self, mut to: D) { self.show(mut to); self.show(mut to) }
}
impl Shown for str { fn show<D: Takes>(self, mut to: D) { to.take(self) } fn width(self) -> usize { self.len } }
impl Shown for String { fn show<D: Takes>(self, mut to: D) { to.take(self) } fn width(self) -> usize { self.len } }
impl<T: Shown> Shown for [T] { fn show<D: Takes>(self, mut to: D) { for x in self { x.show(mut to) } } fn width(self) -> usize { var n = 0usize; for x in self { n += x.width() }; n } }
impl<T: Shown> Shown for [T; 2] { fn show<D: Takes>(self, mut to: D) { for x in self { x.show(mut to) } } fn width(self) -> usize { self.len } }
impl<T: Shown> Shown for Vec<T> { fn show<D: Takes>(self, mut to: D) { for x in self { x.show(mut to) } } fn width(self) -> usize { self.len } }
impl<T: Shown> Shown for Option<T> { fn show<D: Takes>(self, mut to: D) { if self is Some(x) { x.show(mut to) } } fn width(self) -> usize { if self is Some(x) { x.width() } else { 0 } } }
struct Two { a: String, n: u32 }
impl Shown for Two { fn show<D: Takes>(self, mut to: D) { to.take(self.a) } fn width(self) -> usize { self.a.len + self.n as usize } }
enum Way { No, One(String), Both { a: String, b: String } }
impl Shown for Way { fn show<D: Takes>(self, mut to: D) { match self { Way.No => {}, Way.One(a) => to.take(a), Way.Both { a, b } => { to.take(a); to.take(b) } } } fn width(self) -> usize { 3 } }
enum Bad { Now }
fn text(n: u32) -> String needs Alloc { "a text with {n} in it" }
fn list(n: u32) -> Vec<String> needs Alloc { [text(n), text(n + 1)] }
fn two(n: u32) -> Two needs Alloc { Two { a: text(n), n } }
fn may(n: u32) -> Option<String> needs Alloc { if n > 2 { Some(text(n)) } else { None } }
fn tries(n: u32) -> String fails Bad needs Alloc { if n > 90 { fail Bad.Now }; text(n) }
'''
GIVEN = {
    'text': '"number {n}"', 'call': 'text(n)', 'slice of a text': 'text(n)[1..]', 'list': 'list(n)', 'slice of a list': 'list(n)[..1]', 'literal': '[text(n), text(n + 2)]', 'views': '[text(n)[..], "k {n}"]',
    'struct': 'two(n)', 'struct here': 'Two { a: text(n), n }', 'field': 'two(n).a', 'item': 'list(n)[1]', 'option': 'may(n)', 'option here': 'Some(text(n))', 'enum': 'Way.Both { a: text(n), b: text(n + 1) }',
    'if': '(if n > 3 { text(n) } else { text(n + 5) })', 'if of texts': '(if n > 3 { "x {n}" } else { "y {n} z" })', 'match': '(match n { 7 => text(1), _ => text(n) })', 'block': '{ let k = n + 1; text(k) }', 'changed': 'text(n).to_upper()',
    'else': '(may(n) else { text(8) })', 'nested call': 'same(text(n))', 'joined': '"{text(n)}x"', 'nested list': '[list(n), list(n + 3)]',
}
FUNCTIONS = '''fn same<T>(move x: T) -> T { x }
fn put<S: Shown, D: Takes>(x: S, mut to: D) { x.show(mut to) }
fn put_after<S: Shown, D: Takes>(mut to: D, x: S) { x.show(mut to) }
fn counts<S: Shown, D: Takes>(x: S, mut to: D) -> usize { x.show(mut to); x.width() }
fn tells<S: Shown, D: Takes>(x: S, mut to: D) -> String needs Alloc { x.show(mut to); "told {x.width()}" }
fn maybe<S: Shown, D: Takes>(x: S, mut to: D) -> Option<usize> { x.show(mut to); if x.width() > 3 { Some(x.width()) } else { None } }
fn may_fail<S: Shown, D: Takes>(x: S, mut to: D) -> usize fails Bad { x.show(mut to); if x.width() > 900 { fail Bad.Now }; x.width() }
fn both<S: Shown, U: Shown, D: Takes>(x: S, y: U, mut to: D) { x.show(mut to); y.show(mut to) }
fn picks<S: Shown, U: Shown, D: Takes>(x: S, y: U, mut to: D) -> view U { x.show(mut to); y }
fn runs<S: Shown, D: Takes>(x: S, mut to: D, f: fn(mut D, usize)) { x.show(mut to); f(mut to, x.width()) }
struct Pen<P> { p: P, n: usize }
impl<P: Takes> Pen<P> { fn write<S: Shown>(mut self, x: S) { x.show(mut self.p); self.n += 1 } fn on<S: Shown>(mut self, x: S) -> mut Pen<P> { x.show(mut self.p); self } }
trait Draws { fn draw<S: Shown, D: Takes>(self, x: S, mut to: D) }
struct Pen2 {}
impl Draws for Pen2 { fn draw<S: Shown, D: Takes>(self, x: S, mut to: D) { x.show(mut to) } }
'''
USES = {
    'method': 'G.show(mut to)', 'default method': 'G.twice(mut to)', 'function': 'put(G, mut to)', 'after': 'put_after(mut to, G)', 'counts': 'to.take(if counts(G, mut to) > 3 { "a" } else { "b" })', 'tells': 'to.take(tells(G, mut to))',
    'maybe': 'if maybe(G, mut to) is Some(k) { to.take(if k > 9 { "l" } else { "s" }) }', 'fails': 'let k = may_fail(G, mut to) else { 7 }; to.take(if k > 9 { "l" } else { "s" })', 'both': 'both(G, G, mut to)', 'both with a word': 'both(G, "k", mut to)',
    'picks a word': 'let w = "word"; let r = picks(G, w, mut to); to.take(r)', 'callback': 'runs(G, mut to, |mut d, k| d.take(if k > 9 { "l" } else { "s" }))', 'in a closure': 'let f = |mut d: DD, k: u32| put(G, mut d); f(mut to, n)', 'in a loop': 'for i in 0..3u32 { put(G, mut to) }',
    'loop left': 'for i in 0..9u32 { put(G, mut to); if i > 1 { break } }', 'condition': 'if counts(G, mut to) > 2 { to.take("c") }', 'while': 'var i = 0u32; while i < 2 && counts(G, mut to) > 0 { i += 1 }', 'bound as a trait': 'Pen2 {}.draw(G, mut to)',
    'early': 'put(G, mut to); if n > 4 { return }; put(G, mut to)', 'width': 'let k = G.width(); to.take(if k > 9 { "l" } else { "s" })', 'matched': 'match counts(G, mut to) { 0 => to.take("z"), _ => to.take("y") }', 'said': 'to.take("<{counts(G, mut to)}>")', 'also': 'to.also(tells(G, mut to))',
}
CALLERS = {
    'plain': ('fn draw(mut to: Page, n: u32) needs Alloc { BODY }', 'draw(mut p, N)', 'Page'), 'generic': ('fn draw<D: Takes>(mut to: D, n: u32) needs Alloc { BODY }', 'draw(mut p, N)', 'D'),
    'generic beside': ('fn draw<T, D: Takes>(x: T, mut to: D, n: u32) needs Alloc { BODY }', 'draw(0u8, mut p, N)', 'D'), 'method of a generic': ('struct Of<D> { d: D }\nimpl<D: Takes> Of<D> { fn draw(mut self, n: u32) needs Alloc { BODY } }', '{ var o = Of { d: Page { seen: 0 } }; o.draw(N); p.seen += o.d.seen }', 'D'),
    'default': ('trait Draw: Takes { fn draw<D: Takes>(self, mut to: D, n: u32) needs Alloc { BODY } }\nimpl Draw for Page {}', 'Page { seen: 0 }.draw(mut p, N)', 'D'),
    'twice generic': ('fn draw<D: Takes>(mut to: D, n: u32) needs Alloc { BODY }\nfn outer<D: Takes>(mut to: D, n: u32) needs Alloc { draw(mut to, n); draw(mut to, n + 1) }', 'outer(mut p, N)', 'D'),
}
HANDED = {'in place': ('G', 'U'), 'named': ('g', 'let g = G; U'), 'named in a loop': ('g', 'for _ in 0..2u32 { let g = G; U }')}
MODES = [['--debug'], ['--release'], ['--interp']]


def all_programs():
    for (h, (by, around)), (g, given), (u, use), (c, (decl, call, name)) in itertools.product(HANDED.items(), GIVEN.items(), USES.items(), CALLERS.items()):
        body = around.replace('U', use.replace('G', by)).replace('G', given).replace('DD', name)
        yield '%s %s, %s, %s' % (g, h, u, c), decl.replace('BODY', re.sub(r'\bto\b', 'self.d', body) if c == 'method of a generic' else body), call


def run(args, f):
    return subprocess.run([DREAM, 'test', '--no-cache', *args, str(f)], capture_output=True, text=True, errors='replace', timeout=120)


def verdict(item):
    i, group = item
    f = D / ('%05d.dream' % i)
    out = []
    left = []
    for k, (name, decl, call) in enumerate(group):
        def renamed(s):
            return re.sub(r'\b(draw|outer|Of|Draw)\b(?!\()', r'\1_%d' % k, re.sub(r'\b(outer)\(', r'\1_%d(' % k, re.sub(r'(?<![.])\bdraw\(', 'draw_%d(' % k, s)))
        decl, call = (s.replace('Pen2 {}.draw(', 'Pen2 {}.DRAW(') for s in (decl, call))
        decl = re.sub(r'fn draw\b', 'fn draw_%d' % k, decl)
        decl, call = (re.sub(r'(?<=\.)draw\(', 'draw_%d(' % k, renamed(s)).replace('DRAW', 'draw') for s in (decl, call))
        source = '%s\ntest "t%d" { provide Alloc = Heap {}\n    var p = Page { seen: 0 }\n    %s\n    %s\n    expect p.seen == 0 }\n' % (decl, k, call.replace('N', '7'), call.replace('N', '2'))
        left.append((name, source))
    refused = 0
    while left:
        f.write_text(HEAD + FUNCTIONS + ''.join(s for _, s in left))
        r = run(MODES[0], f)
        errors = [int(x) for x in re.findall(r'\.dream:(\d+):\d+: error', r.stderr)]
        if not errors:
            break
        at, lines = [], len((HEAD + FUNCTIONS).splitlines())
        for name, s in left:
            at.append((lines + 1, lines + len(s.splitlines())))
            lines += len(s.splitlines())
        bad = {j for j, (a, b) in enumerate(at) if any(a <= x <= b for x in errors)}
        if not bad:
            return [('WRONG', 'does not say where', f, r.stderr[:300])], 0
        if os.environ.get('SHOW'):
            out += [('refused', left[j][0], f, re.findall(r'error E\d+: .*', r.stderr)[0]) for j in bad]
        refused += len(bad)
        left = [x for j, x in enumerate(left) if j not in bad]
    if not left:
        return out, refused
    said = []
    for mode in MODES:
        r = run(mode, f) if mode != MODES[0] else r
        text = r.stdout + r.stderr
        values = re.findall(r'(\d+) == 0|left: (\d+)', text)
        said.append((re.findall(r'FAILED t?(\d+)', text), values))
        if r.returncode not in (0, 1):
            out.append(('WRONG', 'ends with %d %s' % (r.returncode, mode), f, text[-300:]))
        if mode == MODES[0]:
            for b in re.split(r'(?=FAILED )', text)[1:]:
                if 'never given back' in b:
                    k = int(re.search(r'\bt(\d+)', b).group(1))
                    names = {int(re.search(r'test "t(\d+)"', s).group(1)): n for n, s in left}
                    out.append(('LEAK', names[k], f, re.search(r'\d+ blocks? .*', b).group(0)))
    if any(x != said[0] for x in said[1:]):
        out.append(('WRONG', 'the modes differ', f, str(said)[:300]))
    return out, refused


def main():
    seed, count, jobs = (int(a) for a in (sys.argv[1:] + ['0', '0', '6'][len(sys.argv) - 1:])[:3])
    D.mkdir(exist_ok=True)
    everything = list(all_programs())
    if count:
        everything = random.Random(seed).sample(everything, min(count, len(everything)))
    size = 40
    groups = [everything[i:i + size] for i in range(0, len(everything), size)]
    totals = collections.Counter()
    with cf.ThreadPoolExecutor(jobs) as pool:
        for found, refused in pool.map(verdict, enumerate(groups)):
            totals['refused'] += refused
            for kind, name, f, what in found:
                totals[kind] += 1 if kind != 'refused' else 0
                print(kind, name, f, what)
    print(len(everything), 'functions:', dict(totals))
    sys.exit(totals['WRONG'] + totals['LEAK'] > 0)


main()
