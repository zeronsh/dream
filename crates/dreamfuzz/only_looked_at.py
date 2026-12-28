import collections, concurrent.futures as cf, itertools, json, os, pathlib, re, shutil, subprocess, sys, tempfile
os.environ.setdefault('DREAM_VERIFY', '1')
ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get('DREAM', str(ROOT / 'target/fastrel/dream'))
D = pathlib.Path(tempfile.gettempdir()) / 'only_looked_at'
MOST = int(os.environ.get('MOST', 60))
HEAD = '''use std.alloc.Heap
use std.refs.Ref
@derive(Eq, Clone, Debug)
enum E { A(String), B(u32), C { x: String, n: u32 } }
@derive(Eq, Clone, Debug)
struct R { n: u32, s: String }
@derive(Eq, Clone, Debug)
struct N { e: E, r: R, o: String? }
enum Bad { Low(u32) }
trait Gives { type Of; fn give(self) -> view Self.Of; fn whole(self) -> view Self }
trait Shows<T> { fn shown(self) -> view T }
fn id<T>(t: T) -> view T { t }
fn one_of<T>(a: T, b: T, first: bool) -> view T { if first { a } else { b } }
fn from_a_callback<T, U>(t: T, f: fn(view T) -> view U) -> view U { f(t) }
fn by_one<T>(move t: T) -> Map<u32, T> needs Alloc { var m = Map.new(); m.insert(1, move t); m }
fn a_list<T>(move t: T) -> Vec<T> needs Alloc { [move t] }
fn word(n: u32) -> String needs Alloc { "a word of the case, number {n}" }
'''
CELL = '''struct Seen { v: view (T), k: u32 }
struct Cell { f: T, g: T, k: u32, all: Vec<T>, by: Map<u32, T>, far: Box<T> }
impl Cell {
    fn get(self) -> view (T) { self.f }
    fn choose(self) -> view (T) { if self.k > 0 { self.f } else { self.g } }
    fn named(self) -> view (T) { let x = self.get(); x }
    fn busy(self) -> view (T) needs Alloc { let w = word(self.k); if w.len > 3 { self.f } else { self.g } }
    fn may(self, ok: bool) -> view (T) fails Bad { if !ok { fail Bad.Low(1) }; self.f }
    fn option(self) -> (view (T))? { if self.k > 0 { Some(self.f) } else { None } }
    fn pair(self) -> (view (T), u32) { (self.f, 3) }
    fn kept(self) -> Seen { Seen { v: self.f, k: 4 } }
    fn me(self) -> view Cell { self }
    fn change(mut self) -> mut (T) { self.f }
    fn own(self) -> T needs Alloc { self.f.clone() }
    fn own_option(self) -> (T)? needs Alloc { Some(self.f.clone()) }
    fn own_may(self, ok: bool) -> T fails Bad needs Alloc { if !ok { fail Bad.Low(1) }; self.f.clone() }
}
impl Gives for Cell { type Of = T; fn give(self) -> view (T) { self.f } fn whole(self) -> view Cell { self } }
impl Shows<T> for Cell { fn shown(self) -> view (T) { self.f } }
fn see(c: Cell) -> view (T) { c.f }
fn given<X: Gives>(x: X) -> view X.Of { x.give() }
'''
SHAPES = {
    'option': ('String?', 'Some(word(1))', [('Some(_)', 1, ''), ('None', 0, '')]),
    'option that is none': ('String?', 'None', [('Some(_)', 0, ''), ('None', 1, '')]),
    'enum': ('E', 'E.A(word(1))', [('E.A(_)', 1, ''), ('E.B(_)', 0, ''), ('E.A(_) | E.C { .. }', 1, ''), ('E.C { n, .. }', 0, 'n'), ('E.C { n: 2, .. }', 0, '')]),
    'enum with fields': ('E', 'E.C { x: word(1), n: 7 }', [('E.C { n, .. }', 1, 'n'), ('E.C { .. }', 1, ''), ('E.C { n: 7, .. }', 1, ''), ('E.C { n: 0..=9, x: _ }', 1, ''), ('E.C { n: 8, .. }', 0, ''), ('E.A(_)', 0, '')]),
    'struct': ('R', 'R { n: 7, s: word(1) }', [('R { n: 7, .. }', 1, ''), ('R { n: 8, .. }', 0, ''), ('R { n: 1.., s: _ }', 1, '')]),
    'tuple': ('(u32, String)', '(7, word(1))', [('(7, _)', 1, ''), ('(8, _)', 0, ''), ('(1..=9, _)', 1, '')]),
    'nested': ('N', 'N { e: E.A(word(1)), r: R { n: 7, s: word(2) }, o: Some(word(3)) }', [('N { e: E.A(_), .. }', 1, ''), ('N { o: None, .. }', 0, ''), ('N { r: R { n: 7, .. }, o: Some(_), .. }', 1, ''), ('N { r: R { n, .. }, e: E.A(_), .. }', 1, 'n'), ('N { e: E.B(n), .. }', 0, 'n')]),
    'option of a struct': ('R?', 'Some(R { n: 7, s: word(1) })', [('Some(R { n, .. })', 1, 'n'), ('Some(R { n: 7, .. })', 1, ''), ('Some(R { n: 8, .. })', 0, ''), ('Some(_)', 1, ''), ('None', 0, '')]),
    'option of an enum': ('E?', 'Some(E.C { x: word(1), n: 7 })', [('Some(E.C { n, .. })', 1, 'n'), ('Some(E.A(_))', 0, ''), ('Some(E.C { .. }) | None', 1, ''), ('Some(_)', 1, '')]),
    'option of a tuple': ('(String, u32)?', 'Some((word(1), 7))', [('Some((_, n))', 1, 'n'), ('Some((_, 8))', 0, ''), ('Some((_, 7))', 1, ''), ('Some(_)', 1, '')]),
    'option of an option': ('(String?)?', 'Some(Some(word(1)))', [('Some(Some(_))', 1, ''), ('Some(None)', 0, ''), ('Some(_)', 1, '')]),
    'option of a list': ('Vec<String>?', 'Some([word(1), word(2)])', [('Some(_)', 1, ''), ('None', 0, '')]),
    'option of a box': ('Box<String>?', 'Some(Box.new(word(1)))', [('Some(_)', 1, ''), ('None', 0, '')]),
    'result': ('Result<String, u32>', 'Ok(word(1))', [('Ok(_)', 1, ''), ('Err(_)', 0, ''), ('Err(n)', 0, 'n')]),
    'failed result': ('Result<u32, String>', 'Err(word(1))', [('Err(_)', 1, ''), ('Ok(_)', 0, ''), ('Ok(n)', 0, 'n')]),
    'list': ('Vec<String>', '[word(1), word(2)]', [('[_, ..]', 1, ''), ('[_]', 0, ''), ('[]', 0, '')]),
    'array': ('[E; 2]', '[E.A(word(1)), E.B(7)]', [('[E.A(_), E.B(n)]', 1, 'n'), ('[E.B(_), _]', 0, ''), ('[_, E.B(7)]', 1, '')]),
    'tuple of owners': ('(String, E, u32)', '(word(1), E.C { x: word(2), n: 7 }, 5)', [('(_, E.C { n, .. }, 5)', 1, 'n'), ('(_, E.A(_), _)', 0, ''), ('(_, _, 5)', 1, '')]),
}
GIVERS = {
    'method': ('c.get()', 'P'), 'chosen': ('c.choose()', 'P'), 'named inside': ('c.named()', 'P'), 'with an alloc': ('c.busy()', 'P'), 'function': ('see(c)', 'P'), 'generic': ('id(c.f)', 'P'), 'one of two': ('one_of(c.f, c.g, true)', 'P'),
    'trait': ('c.give()', 'P'), 'generic trait': ('given(c)', 'P'), 'trait with an argument': ('c.shown()', 'P'), 'part of a view': ('c.me().f', 'P'), 'view of a view': ('c.me().get()', 'P'), 'whole': ('c.whole().get()', 'P'),
    'callback': ('from_a_callback(c, |q| q.f)', 'P'), 'closure': ('{ let g = |q: view Cell| q.get(); g(c) }', 'P'), 'closure of the case': ('g()', 'P'), 'block': ('{ c.get() }', 'P'), 'if': ('(if c.k > 0 { c.get() } else { c.choose() })', 'P'), 'if with a place': ('(if c.k > 5 { see(c) } else { c.get() })', 'P'),
    'match': ('(match c.k { 9 => c.choose(), _ => c.get() })', 'P'), 'in brackets': ('(c.get())', 'P'), 'fallible': ('(c.may(true) catch { Bad.Low(_) => see(c) })', 'P'), 'fallible else': ('(c.may(c.k > 5) else { c.get() })', 'P'), 'mut': ('c.change()', 'P'),
    'option': ('c.option()', 'Some(P)'), 'option else': ('(c.option() else { c.get() })', 'P'), 'pair': ('c.pair()', '(P, 3)'), 'pair of now': ('(c.get(), 3)', '(P, 3)'), 'kept': ('c.kept()', 'Seen { v: P, .. }'), 'part of kept': ('c.kept().v', 'P'),
    'first': ('c.all.first()', 'Some(P)'), 'at': ('c.all.at(0)', 'Some(P)'), 'of a map': ('c.by.get(1)', 'Some(P)'), 'next': ('c.all.iter().next()', 'Some(P)'), 'last': ('c.all.iter().filter(|q| c.k > 0).last()', 'Some(P)'), 'box': ('id(c.far)', 'P'), 'a result': ('(try c.may(true))', 'Ok(P)'), 'failed': ('(try c.may(false))', 'Err(Bad.Low(1))'),
    'field': ('c.f', 'P'), 'element': ('c.all[0]', 'P'),
    'own': ('c.own()', 'P'), 'own option': ('c.own_option()', 'Some(P)'), 'own fallible': ('(c.own_may(true) catch { Bad.Low(_) => c.own() })', 'P'), 'own block': ('{ c.own() }', 'P'), 'own if': ('(if c.k > 5 { c.own() } else { c.f.clone() })', 'P'), 'own pair': ('(c.own(), 3)', '(P, 3)'), 'own result': ('(try c.own_may(true))', 'Ok(P)'), 'own first': ('a_list(c.own()).pop()', 'Some(P)'),
}
LOOKS = {
    'if': 'if X is P { seen = V }', 'if not': 'if !(X is P) { seen = 0 } else { seen = 1 }', 'if else': 'if X is P { seen = V } else { seen = 0 }', 'twice': 'if X is P && X is P { seen = 1 }',
    'while': 'while X is P { seen = V; break }', 'while counted': 'var i = 0; while i < 3 && X is P { i += 1; seen = 1 }', 'while counted after': 'var i = 0; while X is P && i < 3 { i += 1; seen = 1 }',
    'match': 'match X { P => { seen = V }, _ => {} }', 'match for a value': 'seen = match X { P => V, _ => 0 }', 'match with a guard': 'match X { P if c.k > 0 => { seen = V }, _ => {} }', 'match after a guard': 'match X { P if c.k > 5 => { seen = 9 }, P => { seen = V }, _ => {} }', 'match not': 'match X { P if c.k > 5 => { seen = 9 }, _ => { seen = T } }', 'match named': 'match X { all => { if all is P { seen = 1 } } }',
    'match that leaves': 'for _ in 0..2 { match X { P => { seen = V; break }, _ => { continue } } }', 'let else': 'for _ in 0..1 { let P = X else { break }; seen = V }', 'let': 'let there = X is P; if there { seen = 1 }', 'and': 'if X is P && c.k > 0 { seen = V }', 'and before': 'if c.k > 0 && X is P { seen = V }', 'or': 'if c.k > 5 || X is P { seen = 1 }', 'or after': 'if X is P || c.k > 5 { seen = 1 }',
    'expect': 'expect (X is P) == (T == 1); seen = T', 'expect it': 'if T == 1 { expect X is P } else { expect !(X is P) }; seen = T', 'assert': 'assert (X is P) == (T == 1); seen = T', 'closure': 'let q = || X is P; if q() { seen = 1 }', 'if of ifs': 'if (if X is P { 1 } else { 0 }) == 1 { seen = 1 }',
    'loop': 'for _ in 0..3 { if X is P { seen = 1 } }', 'second': 'if c.k > 5 { seen = 9 } else if X is P { seen = V }', 'argument': 'seen = (X is P) as u32', 'name first': 'let v = X; if v is P { seen = 1 }', 'both': 'if X is P { if X is P { seen = 1 } }', 'text': 'let t: String = "{X is P}"; if t == "true" { seen = 1 }',
}
PLAIN = {
    'nothing': 'X', 'let _': 'let _ = X', 'equal': 'expect X == X', 'printed': 'let t: String = "{X:?}"; expect t.len > 0', 'lent': 'let p = id(X); let t: String = "{p:?}"; expect t.len > 0', 'cloned': 'let k = X.clone(); expect k == X', 'let': 'let v = X; expect v == v', 'match _': 'match X { _ => {} }', 'match all': 'match X { v => { expect v == v } }', 'if is _': 'let v = X is _; expect v',
}


def cases(shape):
    t, value, patterns = SHAPES[shape]
    for (giver, (x, around)), (look, how) in itertools.product(GIVERS.items(), LOOKS.items()):
        for p, true, bound in patterns:
            if giver == 'failed' and p != patterns[0][0]:
                continue
            q = around.replace('P', f'({p})' if '|' in p and around != 'P' else p, 1) if giver != 'failed' else around
            truth = 1 if giver == 'failed' else true
            v = bound if bound and giver != 'failed' else '1'
            first = how.replace('||', '\0').replace('X is P', f'X is ({p})' if '|' in p and around == 'P' else 'X is P')
            body = re.sub(r'\b[XPVT]\b', lambda m: {'X': x, 'P': q, 'V': v, 'T': str(truth)}[m[0]], first).replace('\0', '||')
            yield f'{giver}; {look}; {p}', body, truth * (7 if v == 'n' and re.search(r'\bV\b', how) else 1)
    for (giver, (x, _)), (look, how) in itertools.product(GIVERS.items(), PLAIN.items()):
        yield f'{giver}; {look} plain', re.sub(r'\bX\b', lambda m: x, how), 0


def written(shape, some):
    t, value, _ = SHAPES[shape]
    text = HEAD + re.sub(r'\bT\b', t, CELL.replace('Shows<T>', '\1').replace('view (T)', f'view ({t})')).replace('\1', f'Shows<{t}>')
    lines = {}
    for name, body, seen in some:
        given = value
        start = 'let g = || c.get(); ' if re.search(r'\bg\(\)', body) else ''
        kind = 'var' if 'c.change()' in body else 'let'
        text += f'test "{len(lines)}" {{\n    provide Alloc = Heap {{}}\n    case_{len(lines)}()\n}}\nfn case_{len(lines)}() needs Alloc {{\n    {kind} c = Cell {{ f: {given}, g: {given}, k: 1, all: [{given}], by: by_one({given}), far: Box.new({given}) }}\n    let was = "{{c.f:?}}{{c.g:?}}{{c.all:?}}{{c.by:?}}{{c.far:?}}".to_string()\n    var seen = 0u32\n    {start}{body}\n'
        text += '    let more: Vec<String> = [word(11), word(12), word(13), word(14)]\n    let now = "{c.f:?}{c.g:?}{c.all:?}{c.by:?}{c.far:?}".to_string()\n'
        text += f'    expect was == now\n    expect seen == {seen}\n    expect more.len == 4\n}}\n'
        lines[name] = text.count('\n')
    return text, lines


def ran(*how):
    r = subprocess.run([DREAM, *map(str, how)], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=300)
    return r.returncode, r.stdout.decode(errors='replace')


def tried(path, shape, some, how):
    text, lines = written(shape, some)
    path.write_text(text)
    code, said = ran(*how, path)
    names = list(lines)
    return code, said, [(k, names[int(k)]) for k in re.findall(r'^FAILED (\d+)$', said, re.M)]


def judged(job):
    shape, k, some = job
    here = D / f'{shape.replace(" ", "_")}_{k}'
    here.mkdir(parents=True, exist_ok=True)
    path, refused, out = here / 'case.dream', [], []
    for _ in range(12):
        text, lines = written(shape, some)
        path.write_text(text)
        env = {**os.environ, 'DREAM_DIAGNOSTICS': 'json'}
        said = subprocess.run([DREAM, 'check', '--leaks', '--no-cache', str(path)], capture_output=True, text=True, timeout=300, env=env).stderr
        said = [json.loads(x) for x in said.split('\n') if x.startswith('{')]
        bad = {}
        for d in said:
            if d['severity'] == 'error':
                at = d['location']['line'] if d.get('location') else 0
                name = next((n for n, last in lines.items() if at <= last), None)
                if at <= text[:text.index('\ntest ')].count('\n') + 1 or name is None:
                    return [('HEAD', shape, '', f"{d['code']} {d['message']} {at}")]
                bad[name] = f"{d['code']} {d['message']}"
        if not bad:
            break
        refused += [('refused', shape, n, m) for n, m in bad.items()]
        some = [c for c in some if c[0] not in bad]
        if not some:
            return refused
    else:
        return refused + [('refused', shape, 'too often', '')]
    told = {next((n for n, last in lines.items() if d['location']['line'] <= last), None) for d in said if d['code'] == 'W0526'}
    wrong = {}
    for how in (['test'], ['test', '-O']):
        left = [c for c in some if c[0] not in wrong]
        for _ in range(len(left) + 1):
            if not left:
                break
            code, said, failed = tried(path, shape, left, how)
            if code == 0 and '0 failed' in said:
                break
            if not failed or ' passed' not in said:
                if len(left) == 1:
                    wrong[left[0][0]] = ('CRASHED', ' '.join(how) + ': ' + ' '.join(said.split())[:200])
                    break
                half = len(left) // 2
                code, said, failed = tried(path, shape, left[:half], how)
                if code == 0:
                    left = left[half:]
                elif not failed or ' passed' not in said:
                    left = left[:half]
                    continue
            for k, n in failed:
                part = said.split(f'FAILED {k}\n', 1)[-1].split('FAILED ')[0]
                kind = 'told' if 'never given back' in part and n in told else 'LEAKS' if 'never given back' in part else 'WRONG'
                wrong[n] = (kind, ' '.join(how) + ': ' + ' '.join(part.split())[:200])
            left = [c for c in left if c[0] not in wrong]
    shutil.rmtree(here / '.dream', ignore_errors=True)
    return refused + [(k, shape, n, m) for n, (k, m) in wrong.items()] + [('right', shape, c[0], '') for c in some if c[0] not in wrong]


def main():
    every = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    start = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    only = sys.argv[3] if len(sys.argv) > 3 else ''
    jobs, at = [], 0
    for shape in SHAPES:
        some = [c for i, c in enumerate(cases(shape)) if (i + start) % every == 0 and only in f'{shape}; {c[0]}']
        jobs += [(shape, k, some[k:k + MOST]) for k in range(0, len(some), MOST)]
    with cf.ThreadPoolExecutor(int(os.environ.get('JOBS', 6))) as pool:
        found = [r for rs in pool.map(judged, jobs) for r in rs]
    count = collections.Counter(f[0] for f in found)
    with open(D / 'found', 'w') as f:
        f.writelines('\t'.join(x) + '\n' for x in found)
    for kind in ('HEAD', 'WRONG', 'CRASHED', 'LEAKS', 'told', 'refused'):
        groups = collections.defaultdict(list)
        for k, shape, name, m in found:
            if k == kind:
                parts = name.split('; ')
                groups[re.sub(r'`[^`]*`', '`..`', m)[:90] + (' ' + name.split('; ')[0] if 'E0' in m else '') if kind in ('refused', 'HEAD') else f'{parts[0]}; {parts[1] if len(parts) > 1 else ""}'].append((shape, name, m))
        for g, xs in sorted(groups.items(), key=lambda g: -len(g[1]))[:int(os.environ.get('SHOWN', 25))]:
            print(f'{kind} {len(xs)}: {g} | {xs[0][0]}; {xs[0][1]} | {xs[0][2][:200]}')
    print(f'{len(found)} cases:', dict(count))
    return any(count[k] for k in ('HEAD', 'WRONG', 'CRASHED', 'LEAKS'))


if __name__ == '__main__':
    sys.exit(main())
