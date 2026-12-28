import collections, concurrent.futures as cf, itertools, os, pathlib, random, re, subprocess, sys, tempfile
os.environ.setdefault('DREAM_VERIFY', '1')

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get('DREAM', str(ROOT / 'target/fastrel/dream'))
D = pathlib.Path(tempfile.gettempdir()) / 'filled_in'
HEAD = '''use std.alloc.Heap
use std.vec.Vec
struct Of { s: str }
trait Says { fn say(self) -> str }
struct Tells { s: str }
impl Says for Tells { fn say(self) -> str { self.s } }
fn text(n: u32) -> String needs Alloc { "number {n}" }
'''
KINDS = {
    'str': ('str', 'V[..]', '""', 'Z', True),
    'struct': ('Of', 'Of { s: V }', 'Of { s: "" }', 'Z.s', False),
    'option': ('Option<str>', 'Some(V[..])', 'None', '(if Z is Some(z) { z } else { "" })', True),
    'pair': ('(str, u32)', '(V[..], 1u32)', '("", 0u32)', 'Z.0', True),
    'bytes': ('[u8]', 'V.bytes()', '"".bytes()', 'str.from_utf8_lossy(Z)', True),
    'lent text': ('view String', '{ let w: view String = V; w }', 'EMPTY', 'Z[..]', True),
    'list': ('Vec<str>', '{ let w: Vec<str> = [V[..]]; move w }', '[""]', 'Z[0]', False),
    'closure': ('move fn() -> str', '{ let c = V[..]; let w: move fn() -> str = move || c; move w }', '{ let c = ""; move || c }', '(Z)()', False),
    'any': ('any Says', '{ let w: any Says = Tells { s: V }; move w }', 'Tells { s: "" }', 'Z.say()', False),
}
WRAPS = {
    'T': ('T', 'X', 'x'),
    'option': ('Option<T>', 'Some(X)', None),
    'pair': ('(T, u32)', '(X, 3u32)', None),
}


def put(kind, wrap, moves):
    ty, make, none, show, copies = KINDS[kind]
    w, given, _ = WRAPS[wrap]
    mode = 'move ' if moves else ''
    take = {'T': 'self.t = move x', 'option': 'if move x is Some(z) { self.t = move z }', 'pair': 'let (z, _) = move x; self.t = move z'}[wrap]
    if not moves:
        take = take.replace('move ', '')
    of = w.replace('T', ty) if wrap != 'T' else ty
    trait = 'trait Puts<T> { fn puts(mut self, %sx: %s) }\n' % (mode, w)
    imp = 'struct Last { t: %s }\nimpl Puts<%s> for Last { fn puts(mut self, %sx: %s) { %s } }\n' % (ty, ty, mode, of, take)
    return trait, imp, given.replace('X', make), of, mode


def ways(trait, imp, given, of, mode, ty, w):
    hand = 'move x' if mode else 'x'
    give = ('move ' if mode else '') + 'G'
    yield 'direct', trait + imp, 'p.puts(%s)' % give
    yield 'function', trait + imp + 'fn go(mut a: Last from x, %sx: %s) { a.puts(%s) }\n' % (mode, of, hand), 'go(mut p, %s)' % give
    yield 'bound', trait + imp + 'fn go<D: Puts<%s>>(mut a: D from x, %sx: %s) { a.puts(%s) }\n' % (ty, mode, of, hand), 'go(mut p, %s)' % give
    yield 'bound untold', trait + imp + 'fn go<D: Puts<%s>>(mut a: D, %sx: %s) { a.puts(%s) }\n' % (ty, mode, of, hand), 'go(mut p, %s)' % give
    yield 'open bound', trait + imp + 'fn go<T, D: Puts<T>>(mut a: D, %sx: %s) { a.puts(%s) }\n' % (mode, w, hand), 'go(mut p, %s)' % give
    yield 'any', trait + imp + 'fn go(mut a: any Puts<%s> from x, %sx: %s) { a.puts(%s) }\n' % (ty, mode, of, hand), 'go(mut p, %s)' % give
    yield 'any lent', trait + imp, '{ let a: mut any Puts<%s> = mut p; a.puts(%s) }' % (ty, give)
    more = trait.replace(' }\n', '; fn twice(mut self, %sx: %s) { self.puts(%s) } }\n' % (mode, w, hand))
    yield 'default', more + imp, 'p.twice(%s)' % give
    yield 'default by a bound', more + imp + 'fn go<D: Puts<%s>>(mut a: D from x, %sx: %s) { a.twice(%s) }\n' % (ty, mode, of, hand), 'go(mut p, %s)' % give
    yield 'supertrait', trait + imp + 'trait Two: Puts<%s> { fn two(mut self, %sx: %s) { self.puts(%s) } }\nimpl Two for Last {}\n' % (ty, mode, of, hand), 'p.two(%s)' % give
    yield 'open supertrait', trait + imp + 'trait Two<T>: Puts<T> { fn two(mut self, %sx: %s) { self.puts(%s) } }\nimpl Two<%s> for Last {}\n' % (mode, w, hand, ty), 'p.two(%s)' % give
    yield 'bound by a supertrait', trait + imp + 'trait Two: Puts<%s> {}\nimpl Two for Last {}\nfn go<D: Two>(mut a: D from x, %sx: %s) { a.puts(%s) }\n' % (ty, mode, of, hand), 'go(mut p, %s)' % give
    yield 'in a closure', trait + imp, '{ let f = |%sx: %s| p.puts(%s); f(%s) }' % (mode, of, hand, give)
    yield 'of a field', trait + imp + 'struct In<D> { d: D }\nimpl<D: Puts<%s>> In<D> { fn put(mut self from x, %sx: %s) { self.d.puts(%s) } }\n' % (ty, mode, of, hand), '{ var i = In { d: move p }; i.put(%s); p = move i.d }' % give
    yield 'in a loop', trait + imp, 'for i in 0..2u32 { p.puts(%s) }' % give
    yield 'by a list', trait + imp + 'fn go<D: Puts<%s>>(mut a: [D] from x, %sx: %s) { a[0].puts(%s) }\n' % (ty, mode, of, hand), '{ var i: Vec<Last> = [move p]; go(mut i, %s); let Some(k) = i.pop() else { return }; p = move k }' % give
    named = trait.replace('Puts<T>', 'Puts').replace('{ fn', '{ type T; fn').replace(': T)', ': Self.T)').replace('<T>', '<Self.T>').replace('(T,', '(Self.T,')
    imp2 = imp.replace('Puts<%s>' % ty, 'Puts').replace('for Last { fn', 'for Last { type T = %s; fn' % ty)
    yield 'own type', named + imp2, 'p.puts(%s)' % give
    yield 'stated type', named + imp2 + 'fn go<D: Puts<T = %s>>(mut a: D from x, %sx: %s) { a.puts(%s) }\n' % (ty, mode, of, hand), 'go(mut p, %s)' % give
    yield 'stated type untold', named + imp2 + 'fn go<D: Puts<T = %s>>(mut a: D, %sx: %s) { a.puts(%s) }\n' % (ty, mode, of, hand), 'go(mut p, %s)' % give


def others(kind):
    ty, make, none, show, copies = KINDS[kind]
    last = 'struct Last { t: %s }\n' % ty
    new = 'trait Make<T> { fn make(move x: T) -> Self }\n' + last + 'impl Make<%s> for Last { fn make(move x: %s) -> Last { Last { t: move x } } }\n' % (ty, ty)
    yield 'made', new, 'p = Last.make(G)'
    yield 'made by a bound', new + 'fn go<D: Make<%s>>(move x: %s) -> D { D.make(move x) }\n' % (ty, ty), 'p = go(G)'
    yield 'made by an open bound', new + 'fn go<T, D: Make<T>>(move x: T) -> D { D.make(move x) }\n', 'p = go(G)'
    to = last + 'trait To<T> { fn to(move self) -> T }\nstruct From { t: %s }\nimpl To<Last> for From { fn to(move self) -> Last { let From { t } = move self; Last { t: move t } } }\n' % ty
    yield 'turned into', to, 'p = From { t: G }.to()'
    yield 'turned into by a bound', to + 'fn go<D: To<Last>>(move d: D) -> Last { (move d).to() }\n', 'p = go(From { t: G })'
    yield 'turned into by an open bound', to + 'fn go<T, D: To<T>>(move d: D) -> T { (move d).to() }\n', 'p = go(From { t: G })'
    each = last + 'trait Each<T> { fn each(move self, f: fn(move T)) }\nstruct From { t: %s }\nimpl Each<Last> for From { fn each(move self, f: fn(move Last)) { let From { t } = move self; f(Last { t: move t }) } }\n' % ty
    yield 'shown', each, 'From { t: G }.each(|move x| p = move x)'
    yield 'shown by a bound', each + 'fn go<D: Each<Last>>(move d: D, f: fn(move Last)) { (move d).each(f) }\n', 'go(From { t: G }, |move x| p = move x)'
    yield 'shown by an open bound', each + 'fn go<T, D: Each<T>>(move d: D, f: fn(move T)) { (move d).each(f) }\n', 'go(From { t: G }, |move x| p = move x)'
    fill = last + 'trait Fill<T> { fn fill(self, mut into: T, move from: T) }\nstruct S {}\nimpl Fill<Last> for S { fn fill(self, mut into: Last, move from: Last) { into = move from } }\n'
    yield 'filled', fill, 'S {}.fill(mut p, Last { t: G })'
    yield 'filled by a bound', fill + 'fn go<D: Fill<Last>>(d: D, mut into: Last from from, move from: Last) { d.fill(mut into, move from) }\n', 'go(S {}, mut p, Last { t: G })'
    yield 'filled by an open bound', fill + 'fn go<T, D: Fill<T>>(d: D, mut into: T, move from: T) { d.fill(mut into, move from) }\n', 'go(S {}, mut p, Last { t: G })'
    swap = last + 'trait Swap<T> { fn swap(mut self, mut x: T) }\nimpl Swap<Last> for Last { fn swap(mut self, mut x: Last) { swap(mut self.t, mut x.t) } }\n'
    yield 'swapped into self', 'use std.mem.swap\n' + swap, '{ var o = Last { t: G }; p.swap(mut o) }'
    yield 'swapped out of self', 'use std.mem.swap\n' + swap, '{ var o = Last { t: G }; o.swap(mut p) }'
    yield 'swapped by a bound', 'use std.mem.swap\n' + swap + 'fn go<D: Swap<Last>>(mut d: D from x, mut x: Last from d) { d.swap(mut x) }\n', '{ var o = Last { t: G }; go(mut p, mut o) }'


def program(kind, decls, call, wrong):
    ty, make, none, show, copies = KINDS[kind]
    given = 'let v = text(3)'
    body = '    %s\n    { %s }\n' % (given, call) if not wrong else '    { %s; %s }\n' % (given, call)
    uses = ''.join(l + '\n' for l in decls.splitlines() if l.startswith('use '))
    decls = '\n'.join(l for l in decls.splitlines() if not l.startswith('use ')) + '\n'
    return uses + HEAD + decls + 'fn main() needs Out { provide Alloc = Heap {}\n    let empty = text(0)\n    var p = Last { t: %s }\n%s    let again = text(8)\n    Out.println("{%s} {again}")\n}\n' % (none.replace('EMPTY', 'empty'), body, show.replace('Z', 'p.t'))


def all_programs():
    for kind, (ty, make, none, show, copies) in KINDS.items():
        found = []
        for wrap, moves in itertools.product(WRAPS, [False, True]):
            if not moves and not copies:
                continue
            trait, imp, given, of, mode = put(kind, wrap, moves)
            for name, decls, call in ways(trait, imp, given, of, mode, ty, WRAPS[wrap][0]):
                call = call.replace('move G', given).replace('G', given)
                found.append(('%s, %s of %s%s' % (name, wrap, kind, ', moved' if moves else ''), decls, call))
        for name, decls, call in others(kind):
            found.append(('%s, %s' % (name, kind), decls, call.replace('G', make)))
        for name, decls, call in found:
            call = call.replace('V[', 'v[').replace('V.', 'v.').replace('V }', 'v }')
            call = re.sub(r'\bV\b', 'v', call)
            for wrong in [False, True]:
                yield name, wrong, program(kind, decls, call, wrong)


def verdict(item):
    i, (name, wrong, source) = item
    f = D / ('%05d.dream' % i)
    f.write_text(source)
    seen = []
    for args in [['--interp'], []] if not wrong else [['--interp']]:
        r = subprocess.run([DREAM, 'run', '--no-cache', *args, str(f)], capture_output=True, text=True, errors='replace', timeout=120)
        codes = sorted(set(re.findall(r'error (E\d+)', r.stderr)))
        seen.append((codes, r.returncode, r.stdout.strip()))
    codes = seen[0][0]
    borrow = [c for c in codes if c.startswith('E05')]
    if codes and len(borrow) != len(codes):
        return 'INVALID', name, wrong, f, codes
    if wrong:
        return ('right' if borrow else 'WRONG'), name, wrong, f, codes or seen
    if codes:
        return 'REFUSED', name, wrong, f, codes
    return ('right' if all(s[1] == 0 and s[2] == 'number 3 number 8' for s in seen) else 'WRONG'), name, wrong, f, seen


def main():
    seed, count, jobs = (int(a) for a in (sys.argv[1:] + ['0', '0', '6'][len(sys.argv) - 1:])[:3])
    D.mkdir(exist_ok=True)
    everything = list(enumerate(all_programs()))
    if count:
        everything = random.Random(seed).sample(everything, min(count, len(everything)))
    totals = collections.Counter()
    with cf.ThreadPoolExecutor(jobs) as pool:
        for kind, name, wrong, f, codes in pool.map(verdict, everything):
            totals[kind, wrong] += 1
            if kind == 'WRONG' or os.environ.get('SHOW') and kind != 'right':
                print(kind, 'ended' if wrong else 'alive', name, f, codes)
    print(len(everything), 'programs:', ', '.join('%s %s: %d' % ('ended' if w else 'alive', k, n) for (k, w), n in sorted(totals.items())))
    sys.exit(any(k == 'WRONG' for k, _ in totals))


main()
