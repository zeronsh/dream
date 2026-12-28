import collections, concurrent.futures as cf, os, pathlib, random, re, subprocess, sys, tempfile, time
os.environ.setdefault('DREAM_VERIFY', '1')

from apart import ODD, apart, layers

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get('DREAM', str(ROOT / 'target/fastrel/dream'))
D = pathlib.Path(tempfile.gettempdir()) / 'part_or_whole'
HEAD = '''use std.alloc.Heap
use std.cores.Cores
use std.thread.{Threads, threads}
use std.time.seconds
enum Bad { No }
struct Two { a: String, l: Vec<u8> }
struct Deep { a: Two, b: Two, n: usize }
fn list(n: usize) -> Vec<u8> needs Alloc { var v: Vec<u8> = []; for i in 0..n + 9 { v.push(i as u8 % 7 + 1) }; v }
fn text(n: usize) -> String needs Alloc { "a text of {n} letters" }
fn two(n: usize) -> Two needs Alloc { Two { a: text(n), l: list(n) } }
fn deep(n: usize) -> Deep needs Alloc { Deep { a: two(n), b: two(n + 1), n: n } }
fn sum(v: [u8]) -> usize { var s = 0usize; for b in v { if b > 127 { panic("given back too early") }; s += b as usize }; s }
@noinline
fn eats(move v: Vec<u8>) -> usize { sum(v) }
@noinline
fn eats_text(move v: String) -> usize { sum(v.bytes()) % 97 }
@noinline
fn eats_two(move v: Two) -> usize { sum(v.l) + v.a.len }
@noinline
fn eats_deep(move v: Deep) -> usize { sum(v.a.l) + v.b.a.len }
fn faults(k: usize) -> usize fails Bad { if k == 3 { fail Bad.No }; k }
fn runs(f: once fn() -> usize) -> usize { f() }
@noinline
fn runs_apart(f: once fn() -> usize) -> usize { f() }
fn gives<T>(f: once fn() -> T) -> T { f() }
fn may(f: once fn() -> usize, n: usize) -> usize { if n % 4 < 2 { f() } else { 1 } }
@noinline
fn stays<T>(x: T) -> usize { _ = x; 1 }
trait Listed {
    fn made(n: usize) -> Self needs Alloc
    fn total(self) -> usize
    fn add(mut self, b: u8) needs Alloc
}
impl Listed for Vec<u8> {
    fn made(n: usize) -> Vec<u8> needs Alloc { list(n) }
    fn total(self) -> usize { sum(self) }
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
struct Runner { n: usize }
impl Runner { fn run(self, f: once fn() -> usize) -> usize { f() + self.n } }
fn stay_apart() needs Alloc { var one = list(8); var two = list(8); var three = text(3); one[0] = 77; two[0] = 5; three.push_str("x"); if one[0] != 77 || two[0] != 5 || three.len != 20 { panic("one block for two") } }
'''
VALUES = {
    'two': ('two(n)', ['eats_two(move x)', 'eats(move x.l)', 'eats_text(move x.a)', '{ let Two { a, l } = move x; eats(move l) + a.len }', '{ let y = move x.l; sum(y) }', '{ let y = move x; eats(move y.l) }', 'x.a.len', 'sum(x.l)', '3']),
    'deep': ('deep(n)', ['eats_deep(move x)', 'eats_two(move x.a)', 'eats_two(move x.b)', 'eats(move x.a.l)', 'eats_text(move x.a.a)', 'eats(move x.b.l)', '{ let y = move x.a; eats(move y.l) }', 'x.n', 'x.b.a.len']),
    'pair': ('(list(n), text(n), two(n))', ['eats(move x.0)', 'eats_text(move x.1)', 'eats_two(move x.2)', 'eats(move x.2.l)', '{ let (l, t, w) = move x; eats(move l) + t.len + w.a.len }', 'x.1.len', '4']),
    'option': ('Some(two(n))', ['if move x is Some(v) { eats_two(move v) } else { 1 }', 'if move x is Some(v) { eats(move v.l) } else { 1 }', 'if x is Some(v) { v.a.len } else { 1 }', '5']),
    'list': ('list(n)', ['eats(move x)', '{ let y = move x; sum(y) }', 'sum(x)', '6']),
}
CHANGES = {
    'two': ['x.a.push_str("c")', 'x.l.push(3)', 'x.a = text(n)', 'x.l = list(n + 1)', '_ = eats(move x.l); x.l = list(n)', '_ = eats_two(move x); x = two(n)', 'if n % 2 == 0 { _ = eats_text(move x.a); x.a = text(n) }'],
    'deep': ['x.a.a.push_str("c")', 'x.b.l.push(3)', 'x.b = two(n)', '_ = eats(move x.b.l); x.b.l = list(n)', '_ = eats_two(move x.a); x.a = two(n)', 'if n % 3 == 0 { _ = eats(move x.a.l); x.a.l = list(n) }', 'if n > 2 { _ = eats_deep(move x); x = deep(n) }'],
    'pair': ['x.0.push(2)', 'x.1 = text(n)', '_ = eats(move x.0); x.0 = list(n)', 'if n % 2 == 1 { _ = eats_two(move x.2); x.2 = two(n) }'],
    'option': ['x = Some(two(n))', 'if move x is Some(v) { _ = eats_two(move v) }; x = Some(two(n + 1))'],
    'list': ['x.push(4)', 'x = list(n + 1)', '_ = eats(move x); x = list(n)'],
}
IO = ('spawn', 'scope', 'within')


ANY = ((r'\blist\(', 'L.made('), (r'\bsum\(', 'total('), (r'\beats(_two|_deep)?\(', r'eats\1_any('), (r'\btwo\(', 'two_of<L>('), (r'\bdeep\(', 'deep_of<L>('), (r'\bTwo\b', 'TwoOf'), (r'Option<TwoOf>', 'Option<TwoOf<L>>'), (r'\.push\(', '.add('))


class Maker:
    def __init__(self, r, uses, changes):
        self.r, self.uses, self.changes, self.n = r, uses, changes, 0

    def name(self, of):
        self.n += 1
        return of + str(self.n)

    def cond(self):
        return self.r.choice(['n % 2 == 0', 'n % 3 == 1', 'n > 3'])

    def how(self):
        return '||' if self.changes else self.r.choice(['||', 'move ||'])

    def body(self, depth):
        body = self.ways(depth)
        return f'{{ {self.r.choice(self.changes)}; {body} }}' if self.changes and self.r.random() < .4 else body

    def ways(self, depth):
        r = self.r
        if depth == 0 or r.random() < .15:
            return r.choice(self.uses)
        w, b = r.randrange(15), lambda: self.body(depth - 1)
        if w < 4:
            return f'if {self.cond()} {{ {b()} }} else {{ {b()} }}'
        if w == 4:
            return f'match n % 3 {{ 0 => {{ {b()} }}, 1 => {{ {b()} }}, _ => {{ {b()} }} }}'
        if w == 5:
            return f'{{ if {self.cond()} {{ return {{ {b()} }} }}; {b()} }}'
        if w == 6:
            i, s = self.name('i'), self.name('r')
            return f'{{ var {s} = 0usize; for {i} in 0..3usize {{ if {i} == n % 4 {{ {s} += {{ {b()} }}; break }} }}; {s} }}'
        if w == 7:
            i, s = self.name('i'), self.name('r')
            return f'{{ var {s} = 0usize; var {i} = 0usize; while {i} < 4 {{ {i} += 1; if {i} == n {{ {s} += {{ {b()} }}; break }} }}; {s} }}'
        if w == 8:
            s = self.name('r')
            return f'{{ var {s} = 0usize; if {self.cond()} {{ {s} += {{ {b()} }} }}; {s} + 1 }}'
        if w == 9:
            s, t = self.name('r'), self.name('r')
            return f'{{ let {s} = {{ {b()} }}; let {t} = {{ {b()} }}; {s} + {t} }}'
        if w == 10:
            g = self.name('g')
            return f'{{ let {g} = {self.how()} {{ {b()} }}; {g}() }}'
        if w == 11:
            return f'{r.choice(["runs", "runs_apart", "gives"])}({self.how()} {{ {b()} }})'
        if w == 12:
            z = self.name('z')
            return f'{{ let {z} = faults(n) catch {{ _ => return 1 }}; {z} + {{ {b()} }} }}'
        if w == 14:
            z = self.name('z')
            return f'{{ provide Alloc = Heap {{}}; let {z} = list(n); {{ {b()} }} + eats(move {z}) }}'
        s = self.name('r')
        return f'{{ let {s} = loop {{ if {self.cond()} {{ break {{ {b()} }} }}; break {{ {b()} }} }}; {s} }}'


SITES = {
    'called': ('let f = HOW B; s += f()', 1), 'handed': ('s += runs(HOW B)', 1), 'handed apart': ('s += runs_apart(HOW B)', 1), 'generic': ('s += gives(HOW B)', 1), 'method': ('s += Runner { n: 0 }.run(HOW B)', 1),
    'may run': ('s += may(HOW B, n)', 0), 'called in a branch': ('let f = HOW B; if n % 4 != 1 { s += f() }', 0), 'in a loop': ('for _ in 0..2usize { MAKE; s += runs(HOW B) }', 2), 'kept in a loop': ('for _ in 0..2usize { MAKE; let f = HOW B; s += f() }', 2),
    'spawn': ('let t = Io.spawn(HOW B); s += Io.wait(move t)', 1), 'scope': ('Io.scope(|mut ts| { ts.spawn(HOW { if { B } > 99999 { panic("no") } }) })', 0), 'within': ('let o = Io.within(seconds(50), HOW B) catch { _ => None }; if o is Some(k) { s += k }', 1),
    'thread': ('threads(|mut ts| { ts.start(HOW { if { B } > 99999 { panic("no") } }) })', 0), 'plain': ('s += p(n)', 1),
}


def make(seed, apart):
    r = random.Random(seed)
    kind = r.choice(['two', 'two', 'two', 'deep', 'deep', 'pair', 'option', 'list'])
    made, uses = VALUES[kind]
    uses = r.sample(uses, r.randint(2, min(4, len(uses))))
    of = {'option': ': Option<Two>'}.get(kind, '')
    changes = CHANGES[kind] if r.random() < .5 else []
    value, word = made, 'var' if changes else r.choice(['let', 'let', 'var'])
    made = f'{word} x{of} = {value}'
    site, how = r.choice([s for s in SITES if apart or s not in IO and s != 'thread']), '||' if changes else r.choice(['||', 'move ||', 'move ||'])
    text, times = SITES[site]
    body = layers(r, Maker(r, uses, changes).body(r.choice([1, 1, 2, 2, 3])), ['runs', 'runs_apart', 'gives'])
    io = site in IO
    text = text.replace('HOW', how).replace('B', '{ ' + body + ' }')
    text = text.replace('MAKE', made) if 'MAKE' in text else made + '; ' + text if site != 'plain' else text
    if word == 'var' and site != 'plain' and 'loop' not in site and r.random() < .4:
        text += f'; x = {value}; if stays(x) == 0 {{ panic("nothing in it") }}'
    is_any = random.Random(f'{seed} generic').random() < .5
    if is_any:
        for what, by in ANY:
            made, body, text = (re.sub(what, by, t) for t in (made, body, text))
    return f'{kind}, {site}, {how}' + ', changes' * bool(changes) + ', filled again' * ('nothing in it' in text) + ', generic' * is_any, made, body, text, times, io


def shape(k, one):
    name, made, body, text, times, io = one
    needs = 'needs Alloc' + ', Io' * io
    of, by, its = ('<L: Listed>', '<L>', '<Vec<u8>>') if name.endswith('generic') else ('', '', '')
    same = f'let w = p{k}{by}(n) * {times}; if s != w {{ panic("{{s}} and not {{w}}") }}; ' if times else ''
    text = re.sub(r'\bp\(n\)', f'p{k}{by}(n)', text)
    return f'''fn p{k}{of}(n: usize) -> usize needs Alloc {{ {made}; {body} }}
fn t{k}{of}(n: usize) -> usize {needs} {{ var s = 0usize; {text}; {same}stay_apart(); s }}
test "t{k}" {{
    provide Alloc = Heap {{}}
{"    provide Io = Cores.new(2)" + chr(10) if io else ""}    var all = 0usize
    for n in 0..6usize {{ all += t{k}{its}(n) }}
    let got = all
    expect got == 0
}}
'''


def run(args, f):
    return subprocess.run([DREAM, 'test', '--no-cache', *args, str(f)], capture_output=True, text=True, errors='replace', timeout=170)


def verdict(item):
    seed, size = item
    f = D / f'{seed}.dream'
    names = [make(seed * 1000 + k, seed % 2 == 0) for k in range(size)]
    left = [(k, shape(k, one)) for k, one in enumerate(names)]
    head = apart(HEAD, seed) + ODD
    out, refused = [], collections.Counter()
    while left:
        f.write_text(head + ''.join(s for _, s in left))
        r = run(['--debug'], f)
        lines, at = len(head.splitlines()), []
        for k, s in left:
            at.append((lines + 1, lines + len(s.splitlines()), k))
            lines += len(s.splitlines())
        errors = [(int(x), c) for x, c in re.findall(r'\.dream:(\d+):\d+: error (\w+)', r.stderr)] + [(int(x), 'also') for l in re.findall(r'also at (.*)', r.stderr) for x in re.findall(r'(\d+):\d+', l)] * ('error ' in r.stderr)
        if not any(c != 'also' for _, c in errors):
            break
        bad = {k: c for a, b, k in at for x, c in errors if a <= x <= b and c != 'also'}
        if not bad:
            return [('WRONG', 'does not say where', f, r.stderr[:300])], refused, len(names)
        refused.update(bad.values())
        left = [x for x in left if x[0] not in bad]
    if not left:
        return out, refused, 0
    lines_told, is_leak = set(), False
    for line in subprocess.run([DREAM, 'check', '--no-cache', str(f)], capture_output=True, text=True, errors='replace', timeout=170).stderr.splitlines():
        if m := re.match(r'\S*\.dream:(\d+):\d+: \w+ (\w+)', line):
            is_leak = m[2] == 'W0526'
            lines_told |= {int(m[1])} if is_leak else set()
        elif is_leak and (m := re.match(r'\s+also at (.*)', line)):
            lines_told |= {int(x) for x in re.findall(r'(\d+):\d+', m[1])}
    told = {k for a, b, k in at if any(a <= x <= b for x in lines_told)}
    with_io = any(names[k][-1] or ', thread,' in names[k][0] for k, _ in left)
    first = None
    for mode in (['--debug'], ['--release'], ['--small'], ['--interp']):
        if mode == ['--interp'] and with_io:
            continue
        r = run(mode, f) if mode != ['--debug'] else r
        text = r.stdout + r.stderr
        blocks = {int(m[1]): b for b in re.split(r'(?m)^(?=FAILED )', text) if (m := re.match(r'FAILED t(\d+)', b))}
        for k, b in blocks.items():
            if re.search(r'given back before|panic|too early|one block for two|and not', b):
                out.append(('WRONG', f'{mode[0]} t{k} {names[k][0]}', f, names[k][2] + ' ' + b[:300]))
            if mode == ['--debug'] and 'never given back' in b:
                out.append(('NAMED' if k in told else 'SILENT', f't{k} {names[k][0]}', f, names[k][2]))
        if mode == ['--debug']:
            for k in told:
                if 'never given back' not in blocks.get(k, '') and not re.search(r'given back before|panic', blocks.get(k, '')):
                    out.append(('FALSE', f't{k} {names[k][0]}', f, names[k][2]))
        got = {k: re.findall(r'left: +(\d+)', b) for k, b in blocks.items()}
        if r.returncode not in (0, 1) or 'internal compiler error' in text or len(blocks) + text.count('ok ') == 0:
            out.append(('WRONG', f'{mode[0]} ends with {r.returncode}', f, text[-400:]))
        elif first is not None and any(got[k] != first[k] for k in got if got[k] and first.get(k)):
            out.append(('WRONG', f'{mode[0]} differs', f, str([k for k in got if got[k] and first.get(k) and got[k] != first[k]])))
        first = first or got
    return out, refused, len(left)


def main():
    seed, seconds_, jobs = (int(a) for a in (sys.argv[1:] + ['0', '60', '3'][len(sys.argv) - 1:])[:3])
    size = int(os.environ.get('SIZE', '40'))
    D.mkdir(exist_ok=True)
    totals, refusals, count, until = collections.Counter(), collections.Counter(), 0, time.time() + seconds_

    def go(i):
        return verdict((seed * 10000 + i, size)) if time.time() < until else None
    with cf.ThreadPoolExecutor(jobs) as pool:
        for found in pool.map(go, range(100000 if seconds_ > 600 else 3000)):
            if found is None:
                break
            out, refused, n = found
            count += n
            refusals += refused
            for kind, name, f, what in out:
                totals[kind] += 1
                print(kind, name, f, what.replace('\n', ' '), flush=True)
    print(count, 'functions:', dict(totals), 'refused:', dict(refusals))
    sys.exit(totals['WRONG'] > 0)


main()
