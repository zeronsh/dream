import collections, concurrent.futures as cf, itertools, os, pathlib, random, re, subprocess, sys, tempfile
os.environ.setdefault('DREAM_VERIFY', '1')

from apart import ODD, apart, layers
from generic import ITS, LISTED, OF, over_any

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get('DREAM', str(ROOT / 'target/fastrel/dream'))
D = pathlib.Path(tempfile.gettempdir()) / 'not_called'
HEAD = '''use std.alloc.{Arena, Heap}
use std.cores.Cores
use std.time.seconds
use std.box.Box
enum Bad { No, Other(String) }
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
fn eats_box(move v: Box<Two>) -> usize { sum(v.l) + v.a.len }
fn same(k: usize) -> usize { k }
fn runs(f: once fn() -> usize) -> usize { f() }
fn gives<T>(f: once fn() -> T) -> T { f() }
fn faults(k: usize) -> usize fails Bad { if k == 3 { fail Bad.No }; k }
fn more(mut v: Vec<u8>) -> usize needs Alloc { for i in 0..20usize { v.push(i as u8) }; v.len }
fn more_text(mut v: String) -> usize needs Alloc { for i in 0..9usize { v.push_str("more") }; v.len }
@noinline
fn another(mut v: Vec<u8>) -> usize needs Alloc { let n = v.len; v = list(n + 1); v.len }
@noinline
fn another_text(mut v: String) -> usize needs Alloc { let n = v.len; v = text(n + 1); v.len }
@noinline
fn another_two(mut v: Two) -> usize needs Alloc { let n = v.a.len; v = two(n + 1); n }
''' + LISTED + '''@noinline
fn eats_box_any<L: Listed>(move v: Box<TwoOf<L>>) -> usize { v.l.total() + v.a.len }
'''
HELD = {
    'list': ('let x = list(n)', 'eats(move x)'), 'text': ('let x = text(n)', 'eats_text(move x)'), 'struct': ('let x = two(n)', 'eats_two(move x)'), 'box': ('let x = Box.new(two(n))', 'eats_box(move x)'),
    'two of them': ('let x = list(n); let y = text(n)', 'eats(move x) + eats_text(move y)'), 'one is looked at': ('let x = list(n); let y = text(n)', 'eats(move x) + y.len'),
    'in one branch': ('let x = list(n); let y = text(n)', 'if y.len > 20 { eats(move x) } else { y.len }'), 'a part': ('let x = two(n)', 'eats(move x.l)'), 'in a loop': ('let x = [list(n), list(n + 1)]', '{ var s = 0usize; for v in move x { s += eats(move v) }; s }'),
    'by a pattern': ('let x: Option<Vec<u8>> = Some(list(n))', 'if move x is Some(v) { eats(move v) } else { 0 }'), 'and makes': ('let x = list(n)', '{ let k = text(eats(move x)); k.len }'), 'nothing': ('let x = list(n)', 'sum(x)'),
    'a var that is read': ('var x = list(n)', 'sum(x)'), 'a var that changes': ('var x = list(n)', '{ x.push(1); sum(x) }'), 'a var with a new value': ('var x = list(n)', '{ x = list(n + 4); sum(x) }'), 'a part of a var': ('var x = two(n)', '{ x.a.push_str("d"); eats(move x.l) }'),
    'a part on some ways': ('let x = two(n)', 'if n % 2 == 0 { eats(move x.l) } else { x.a.len }'), 'both parts': ('let x = two(n)', 'eats(move x.l) + eats_text(move x.a)'), 'one or the other part': ('let x = two(n)', 'if n % 2 == 0 { eats(move x.l) } else { eats_text(move x.a) }'),
    'a deeper part': ('let x = deep(n)', 'eats(move x.a.l) + x.n'), 'deeper parts': ('let x = deep(n)', 'eats(move x.a.l) + eats_two(move x.b)'), 'a part or all': ('let x = two(n)', 'if n % 2 == 0 { eats(move x.l) } else { eats_two(move x) }'), 'a part of a pair': ('let x = (list(n), text(n), n)', 'eats(move x.0) + x.2'),
    'a part of a var that is read': ('var x = two(n)', 'eats(move x.l) + x.a.len'), 'a part by a pattern': ('let x = two(n)', '{ let Two { a, l } = move x; eats(move l) + a.len }'), 'leaves early': ('let x = two(n)', '{ if n == 3 { return 1 }; eats(move x.l) }'), 'a closure in it': ('let x = two(n)', '{ let g = move || eats(move x.l); g() }'),
}
TAKES = {
    'one branch': 'fn C(f: once fn() -> usize, yes: bool) -> usize { if yes { f() } else { 1 } }',
    'never': 'fn C(f: once fn() -> usize, yes: bool) -> usize { if yes { 2 } else { 1 } }',
    'always': 'fn C(f: once fn() -> usize, yes: bool) -> usize { f() + if yes { 2 } else { 1 } }',
    'early': 'fn C(f: once fn() -> usize, yes: bool) -> usize { if !yes { return 3 }; f() }',
    'match': 'fn C(f: once fn() -> usize, yes: bool) -> usize { match yes { true => f(), false => 5 } }',
    'loop': 'fn C(f: once fn() -> usize, yes: bool) -> usize { for i in 0..4usize { if i == 2 { if !yes { break }; return f() } }; 6 }',
    'and': 'fn C(f: once fn() -> usize, yes: bool) -> usize { if yes && f() > 3 { 1 } else { 0 } }',
    'handed on': 'fn C_in(f: once fn() -> usize, yes: bool) -> usize { if yes { f() } else { 1 } }\nfn C(f: once fn() -> usize, yes: bool) -> usize { C_in(|| f(), yes) }',
    'handed on as it is': '@noinline\nfn C_in(f: once fn() -> usize, yes: bool) -> usize { if yes { f() } else { 1 } }\n@noinline\nfn C(f: once fn() -> usize, yes: bool) -> usize { C_in(f, yes) }',
    'handed on in a branch': 'fn C_in(f: once fn() -> usize, yes: bool) -> usize { if yes { f() } else { 1 } }\n@noinline\nfn C(f: once fn() -> usize, yes: bool) -> usize { if yes { C_in(|| f() + 1, yes) } else { 9 } }',
    'not a copy': '@noinline\nfn C(f: once fn() -> usize, yes: bool) -> usize { if yes { f() } else { 1 } }',
    'generic': 'fn C_in<T>(move other: T, f: once fn() -> T, yes: bool) -> T { if yes { f() } else { other } }\nfn C(f: once fn() -> usize, yes: bool) -> usize { C_in(4usize, || f(), yes) }',
    'own Alloc': 'fn C(f: once fn() -> usize, yes: bool) -> usize { provide Alloc = Arena {}; let k = text(3); if yes { f() + k.len } else { k.len } }',
    'own Heap': 'fn C(f: once fn() -> usize, yes: bool) -> usize { provide Alloc = Heap {}; let k = text(3); if yes { f() + k.len } else { k.len } }',
    'method': 'struct C_s { k: usize }\nimpl C_s { fn run(self, f: once fn() -> usize, yes: bool) -> usize { if yes { f() + self.k } else { self.k } } }\nfn C(f: once fn() -> usize, yes: bool) -> usize { C_s { k: 2 }.run(|| f(), yes) }',
    'trait': 'trait C_t { fn C_run(self, f: once fn() -> usize, yes: bool) -> usize }\nimpl C_t for usize { fn C_run(self, f: once fn() -> usize, yes: bool) -> usize { if yes { f() + self } else { self } } }\nfn C(f: once fn() -> usize, yes: bool) -> usize { 3usize.C_run(|| f(), yes) }',
    'either': 'fn C_in(f: once fn() -> usize, g: once fn() -> usize, yes: bool) -> usize { if yes { f() } else { g() } }\nfn C(f: once fn() -> usize, yes: bool) -> usize { C_in(|| f(), || 7, yes) }',
}
IN_TASKS = {
    'in a task': '@noinline\nfn C(f: once fn() -> usize, yes: bool) -> usize needs Io { var r = 1usize; Io.scope(|mut ts| { ts.spawn(|| { if yes { r = f() } }) }); r }',
    'within': 'fn C(f: once fn() -> usize, yes: bool) -> usize needs Io { let r = Io.within(seconds(50), || { if !yes { return 2 }; f() }) catch { _ => None }; if r is Some(n) { n } else { 9 } }',
    'in one of two tasks': 'fn C(f: once fn() -> usize, yes: bool) -> usize needs Io { var (r, q) = (1usize, 2usize); Io.scope(|mut ts| { ts.spawn(|| { q = if yes { 4 } else { 5 } }); if yes { ts.spawn(|| { r = f() }) } }); r + q }',
    'in a task of another': '@noinline\nfn C_in<T>(f: once fn() -> T, yes: bool) -> Option<T> needs Io { var r: Option<T> = None; Io.scope(|mut ts| { ts.spawn(|| { if yes { r = Some(f()) } }) }); r }\nfn C(f: once fn() -> usize, yes: bool) -> usize needs Io { if C_in(|| f(), yes) is Some(n) { n } else { 5 } }',
    'always in a task': 'fn C(f: once fn() -> usize, yes: bool) -> usize needs Io { var r = 1usize; Io.scope(|mut ts| { ts.spawn(|| { r = f() }) }); if yes { r } else { r + 1 } }',
}
TELLS = {
    'fails before': 'fn C(f: once fn() -> usize, yes: bool) -> usize fails Bad { if !yes { fail Bad.No }; f() }',
    'fails after': 'fn C(f: once fn() -> usize, yes: bool) -> usize fails Bad { let k = f(); if !yes { fail Bad.No }; k }',
    'passes a fault on': 'fn C_in(yes: bool) -> usize fails Bad { if yes { 1 } else { fail Bad.No } }\nfn C(f: once fn() -> usize, yes: bool) -> usize fails Bad { let k = C_in(yes)?; k + f() }',
    'an owned fault': 'fn C(f: once fn() -> usize, yes: bool) -> usize fails Bad needs Alloc { if !yes { fail Bad.Other(text(2)) }; f() }',
}
USES = {
    'plain': 'H; s += C(|| B, yes)', 'in a loop': 'for i in 0..3usize { H; s += C(|| B, yes && i != 1) }', 'in a condition': 'H; if C(|| B, yes) > 3 { s += 1 }', 'in a text': 'H; s += "{C(|| B, yes)}".len',
    'loop left': 'for i in 0..3usize { H; s += C(|| B, yes); if i == 1 { break } }', 'below an Alloc': 'H; { provide Alloc = Arena {}; let k = text(1); s += C(|| B, yes) + k.len }', 'twice': '{ H; s += C(|| B, yes) }; { H; s += C(|| B, !yes) }',
    'in a closure': 'let g = |k: usize| { H; C(|| B, yes) + k }; s += g(1) + g(2)',
}
FAULTS = {
    'caught': 'H; s += C(|| B, yes) catch { _ => 7 }', 'else': 'H; let k = C(|| B, yes) else { 7 }; s += k', 'caught in a loop': 'for _ in 0..3usize { H; let k = C(|| B, yes) catch { _ => continue }; s += k }',
    'passed on': 'fn', 'tried': 'H; if try C(|| B, yes) is Ok(k) { s += k }',
}
KEPT = {
    'list': ('var x = list(n)', 'eats(move x)', 'x = list(n + 2)', 'x.push(5)', 'more(mut x)', 'another(mut x)'), 'text': ('var x = text(n)', 'eats_text(move x)', 'x = "the {n} new one"', 'x.push_str("ab")', 'more_text(mut x)', 'another_text(mut x)'),
    'struct': ('var x = two(n)', 'eats_two(move x)', 'x = two(n + 3)', 'x.l.push(5)', 'more(mut x.l)', 'another_two(mut x)'), 'a field': ('var x = two(n)', 'eats_two(move x)', 'x.a = text(n + 5000)', 'x.a.push_str("cd")', 'more_text(mut x.a)', 'another(mut x.l)'),
    'option': ('var x: Option<Vec<u8>> = Some(list(n))', 'if move x is Some(v) { eats(move v) } else { 2 }', 'x = Some(list(n + 4))', 'x = None', '{ x = None; x = Some(list(n)); 1 }', '{ x = None; 2 }'),
    'box': ('var x = Box.new(two(n))', 'eats_box(move x)', 'x = Box.new(two(n + 1))', 'x.l.push(4)', 'more(mut x.l)', 'another_two(mut x)'), 'lists': ('var x: Vec<Vec<u8>> = [list(n), list(n + 1)]', '{ var s = 0usize; for v in move x { s += eats(move v) }; s }', 'x = [list(n), list(n + 3)]', 'x.push(list(n))', 'more(mut x[1])', 'another(mut x[0])'),
    'on some ways': ('var x = list(n)', 'if n % 2 == 0 { eats(move x) } else { 4 }', 'x = list(n + 2)', 'x.push(5)', 'more(mut x)', 'another(mut x)'), 'a part': ('var x = two(n)', 'eats(move x.l)', 'x = two(n + 3)', 'x.l = list(n + 1)', 'more(mut x.l)', 'another(mut x.l)'),
    'only looked at': ('var x = list(n)', 'sum(x)', 'x = list(n + 2)', 'x.push(5)', 'more(mut x)', 'another(mut x)'), 'beside another': ('let w = text(n); var x = list(n)', 'eats(move x) + eats_text(move w)', 'x = list(n + 2)', 'x.push(5)', 'more(mut x)', 'another(mut x)'),
}
LATER = {
    'block': '{ NEW; k }', 'changed': '{ CHANGE; k }', 'call': 'k + MORE % 2 * 2', 'call that replaces': 'k + OTHER % 2 * 2', 'if': 'if k % 2 == 0 { NEW; k } else { k }', 'loop': '{ for i in 0..k { if i % 2 == 0 { NEW } else { CHANGE } }; k }', 'only read': '{ let y = LOOK; if y > 0 { k } else { k + 2 } }',
    'twice': '{ NEW; NEW; k }', 'leaves': '{ NEW; if k == 2 { return 70 }; k }', 'may leave': '{ if k == 2 { return 70 }; NEW; k }', 'goes on': '{ NEW; if k == 1 { continue }; k }', 'faults': '{ NEW; faults(k) catch { _ => return 71 } }', 'match': 'match k { 0 => { NEW; 0 }, 1 => { CHANGE; 1 }, _ => k }',
    'not at all': 'faults(k) catch { _ => return 72 }', 'taken and new': '{ let o = move x; NEW; if LOOK > 9999 { 4 } else { k } }', 'another closure': '{ let g = || { NEW }; g(); k }', 'in a deeper call': 'same({ NEW; k }) + same(MORE) % 2 * 2',
}
BESIDE = {
    'may': '@noinline\nfn C(f: once fn() -> usize, k: usize) -> usize { if k % 4 < 2 { f() } else { k } }', 'may, a copy': 'fn C(f: once fn() -> usize, k: usize) -> usize { if k % 4 < 2 { f() } else { k } }', 'always': 'fn C(f: once fn() -> usize, k: usize) -> usize { f() + k }',
    'always, not a copy': '@noinline\nfn C(f: once fn() -> usize, k: usize) -> usize { f() + k }', 'method': 'struct C_s { k: usize }\nimpl C_s { fn run(self, f: once fn() -> usize, k: usize) -> usize { if k % 4 < 2 { f() + self.k } else { self.k } } }\nfn C_not(k: usize) -> C_s { C_s { k: k } }',
    'trait': 'trait C_t { fn C_run(self, f: once fn() -> usize, k: usize) -> usize }\nimpl C_t for usize { fn C_run(self, f: once fn() -> usize, k: usize) -> usize { if k % 4 < 2 { f() + self } else { self } } }',
    'generic': '@noinline\nfn C<T>(f: once fn() -> T, k: T) -> T { let o: Option<T> = None; f() }', 'often': '@noinline\nfn C(f: once fn() -> usize, k: usize) -> usize { for i in 0..k { if i == 1 { return f() } }; 3 }',
    'a task': 'fn C(f: once fn() -> usize, k: usize) -> usize needs Io { let r = Io.within(seconds(50), || { if k % 4 < 2 { f() } else { k } }) catch { _ => None }; if r is Some(n) { n } else { 9 } }',
    'a later closure': '@noinline\nfn C_two(f: once fn() -> usize, k: usize, g: once fn() -> usize) -> usize { if k == 0 { f() } else if k == 1 { g() } else { f() + g() } }\nfn C_not(k: usize) -> usize { k }',
}
CALLED = {'method': 'C_not(2).run(F, L)', 'trait': '3usize.C_run(F, L)', 'a later closure': '{ let z = list(n); C_two(F, L, || eats(move z)) }'}
MODES = [['--debug'], ['--release'], ['--interp']]
LEVELS = random.Random(5)


def all_programs():
    for (h, (made, body)), (c, take), (u, use), how in itertools.product(HELD.items(), [*TAKES.items(), *IN_TASKS.items()], USES.items(), ('||', 'move ||')):
        body = layers(LEVELS, body, ['runs', 'gives'])
        yield f'{h}, {c}, {u}, {how}', take, '    ' + use.replace('|| B', how + ' ' + body).replace('H;', made + ';'), ', Io' if c in IN_TASKS else ''
    for (h, (made, body)), (c, take), (u, use), how in itertools.product(HELD.items(), TELLS.items(), FAULTS.items(), ('||', 'move ||')):
        body = layers(LEVELS, body, ['runs', 'gives'])
        if use == 'fn':
            yield f'{h}, {c}, {u}, {how}', take + '\nfn C_out(n: usize, yes: bool) -> usize fails Bad needs Alloc { %s; let k = C(%s %s, yes)?; k + 1 }' % (made, how, body), '    s += C_out(n, yes) catch { _ => 7 }', ''
        else:
            yield f'{h}, {c}, {u}, {how}', take, '    ' + use.replace('|| B', how + ' ' + body).replace('H;', made + ';'), ''


def all_beside():
    for (h, (made, body, new, change, more, other)), (l, later), (c, take), how in itertools.product(KEPT.items(), LATER.items(), BESIDE.items(), ('||', 'move ||')):
        body = layers(LEVELS, body, ['runs', 'gives'])
        look = {'text': 'eats_text(x.clone())', 'struct': 'x.a.len', 'a field': 'x.a.len', 'a part': 'x.a.len', 'box': 'x.a.len', 'option': '(if x is Some(v) { sum(v) } else { 1 })', 'lists': 'x.len'}.get(h, 'sum(x)')
        later = later.replace('NEW', new).replace('CHANGE', change).replace('MORE', more).replace('OTHER', other).replace('LOOK', look)
        call = CALLED.get(c, 'C(F, L)').replace('F', how + ' ' + body)
        taken, before = ('let y0 = move x; ', CALLED.get(c, 'C(F, L)').replace('F', how + ' ' + re.sub(r'\bx\b', 'y0', body))) if how != '||' else ('', call)
        io = ', Io' if c == 'a task' else ''
        both = ''.join('\nfn C_%s(n: usize, k: usize) -> usize needs Alloc%s { for _ in 0..2usize { %s; %s; if s > 100000 { return s } else if s %% 2 == 1 { return s + 1 } }; 7 }' % (name, io, made, text) for name, text in (('here', 'let s = ' + call.replace('L', later)), ('before', taken + 'let j = %s; let s = %s' % (later, before.replace('L', 'j')))))
        yield f'{h}, {l}, {c}, {how}', take + both, '    for k in 0..5usize { let (a, b) = (C_here(n, k), C_before(n, k)); if a != b { panic("{a} and not {b}") }; s += a }', io


def is_generic(name):
    return random.Random(name).random() < .5


def run(args, f):
    return subprocess.run([DREAM, 'test', '--no-cache', *args, str(f)], capture_output=True, text=True, errors='replace', timeout=170)


def lines_told(f):
    said, told, is_leak = subprocess.run([DREAM, 'check', '--no-cache', str(f)], capture_output=True, text=True, errors='replace', timeout=170).stderr, set(), False
    for line in said.splitlines():
        if m := re.match(r'\S*\.dream:(\d+):\d+: \w+ (\w+)', line):
            is_leak = m[2] == 'W0526'
            told |= {int(m[1])} if is_leak else set()
        elif is_leak and (m := re.match(r'\s+also at (.*)', line)):
            told |= {int(x) for x in re.findall(r'(\d+):\d+', m[1])}
    return told


def verdict(item):
    i, group = item
    f = D / ('%05d.dream' % i)
    head = apart(HEAD, i) + ODD
    out, left, refused = [], [], collections.Counter()
    for k, (name, take, use, io) in enumerate(group):
        of, its = '', ''
        if is_generic(name):
            whole = re.split(r'\n(?=fn C_(?:out|here|before)\()', take)
            take, of, its = '\n'.join([whole[0], *(re.sub(r'^fn (\w+)\(', r'fn \1%s(' % OF, over_any(x)) for x in whole[1:])]), OF, ITS
            use = re.sub(r'\b(C_(?:out|here|before))\(', r'\1<L>(', over_any(use))
            name += ', generic'
        take = apart(take, i * 100 + k)
        take, use = (re.sub(r'\bC(_\w+)?\b(?!\.)', lambda m: 'c%d%s' % (k, m[1] or ''), s) for s in (take, use))
        left.append((name, '%s\nfn t%d%s(n: usize, yes: bool) -> usize needs Alloc%s {\n    var s = 0usize\n%s\n    s\n}\ntest "t%d" {\n    provide Alloc = Heap {}\n%s    let k = t%d%s(3, true) * 1000 + t%d%s(4, false)\n    expect k == 0\n}\n' % (take, k, of, io, use, k, '    provide Io = Cores.new(2)\n' * bool(io), k, its, k, its)))
    while left:
        f.write_text(head + ''.join(s for _, s in left))
        r = run(MODES[0], f)
        errors = [(int(x), c) for x, c in re.findall(r'\.dream:(\d+):\d+: error (\w+: .*)', r.stderr)] + [(int(x), 'also') for l in re.findall(r'also at (.*)', r.stderr) for x in re.findall(r'(\d+):\d+', l) if 'error' in r.stderr]
        if not any(c != 'also' for _, c in errors):
            break
        at, lines = [], len(head.splitlines())
        for name, s in left:
            at.append((lines + 1, lines + len(s.splitlines())))
            lines += len(s.splitlines())
        bad = {j: c for j, (a, b) in enumerate(at) for x, c in errors if a <= x <= b and c != 'also'}
        if not bad:
            return [('WRONG', 'does not say where', f, r.stderr[:300])], refused
        for j, c in bad.items():
            refused[c[:5]] += 1
            if os.environ.get('SHOW'):
                out.append(('refused', left[j][0], c, ''))
        left = [x for j, x in enumerate(left) if j not in bad]
    if not left:
        return out, refused
    names = {re.search(r'test "(t\d+)"', s)[1]: n for n, s in left}
    said = []
    for mode in MODES:
        if mode == ['--interp'] and any(io for *_, io in group):
            continue
        r = run(mode, f) if mode != MODES[0] else r
        text = r.stdout + r.stderr
        blocks = {re.match(r'FAILED (t\d+)', b)[1]: b for b in re.split(r'(?m)^(?=FAILED )', text) if re.match(r'FAILED t\d+', b)}
        said.append(re.findall(r'left: +(\d+)', text))
        if r.returncode not in (0, 1) or re.search(r'too early|given back before|already|panic', text):
            out.append(('WRONG', 'ends with %d %s' % (r.returncode, mode), f, text[-400:]))
        if mode == MODES[0]:
            told, start = lines_told(f), len(head.splitlines())
            lies = {}
            for name, s in left:
                lies[re.search(r'test "(t\d+)"', s)[1]] = range(start + 1, start + len(s.splitlines()) + 1)
                start += len(s.splitlines())
            for t, b in blocks.items():
                if 'never given back' in b:
                    is_told = any(x in lies[t] for x in told)
                    out.append(('NAMED' if is_told else 'LEAK', names[t], f, ' + '.join(re.findall(r'\d+ blocks? made', b))))
    if any(x != said[0] for x in said[1:]):
        out.append(('WRONG', 'the modes differ', f, str(said)[:400]))
    return out, refused


def main():
    seed, count, jobs = (int(a) for a in (sys.argv[1:] + ['0', '0', '6'][len(sys.argv) - 1:])[:3])
    D.mkdir(exist_ok=True)
    everything = {'called': all_programs, 'beside': all_beside}[os.environ.get('WHICH', 'called')]()
    everything = list(everything)
    if count:
        everything = random.Random(seed).sample(everything, min(count, len(everything)))
    size = int(os.environ.get('SIZE', '40'))
    groups = [everything[i:i + size] for i in range(0, len(everything), size)]
    totals, refusals = collections.Counter(), collections.Counter()
    with cf.ThreadPoolExecutor(jobs) as pool:
        for found, refused in pool.map(verdict, enumerate(groups)):
            refusals += refused
            for kind, name, f, what in found:
                totals[kind] += kind != 'refused'
                print(kind, name, f, what, flush=True)
    print(len(everything), 'functions:', dict(totals), 'refused:', dict(refusals))
    sys.exit(totals['WRONG'] + totals['LEAK'] + totals['NAMED'] > 0)


main()
