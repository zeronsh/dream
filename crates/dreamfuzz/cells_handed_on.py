import collections, concurrent.futures as cf, os, pathlib, random, shutil, subprocess, sys, tempfile
os.environ.setdefault('DREAM_VERIFY', '1')
ROOT = pathlib.Path(__file__).resolve().parents[2]
NEW = os.environ.get('DREAM', str(ROOT / 'target/fastrel/dream'))
OLD = os.environ.get('OLD')
HEAD = '''use std.alloc.{Arena, Heap}
use std.refs.Ref
trait Mark {}
trait Same { fn same(self) -> Self from self }
trait Gives<T> { fn give(self) -> T from self }
struct V { a: [u8; 4], s: [u8] }
struct S<T> { c: Ref<T> }
struct H<T> { x: T }
struct L<T> { l: [T] }
struct B<T> { l: [T], x: T }
impl Mark for V {}
impl Mark for str {}
impl Mark for Ref<str> {}
impl Same for V { fn same(self) -> V { V { a: self.a, s: self.a[..] } } }
impl Same for str { fn same(self) -> str { self } }
impl Same for Ref<str> { fn same(self) -> Ref<str> { self } }
impl Gives<V> for V { fn give(self) -> V from self { V { a: self.a, s: self.a[..] } } }
impl Gives<str> for str { fn give(self) -> str from self { self } }
impl Gives<Ref<str>> for Ref<str> { fn give(self) -> Ref<str> from self { self } }
fn pass<T: Copy>(x: T) -> T from x { x }
fn passed<T: Copy>(c: Ref<T>) -> Ref<T> from c { c }
'''
FORMS = {'one': 'T', 'list': '[T]', 'view': 'view T', 'array': '[T; 2]', 'cell': 'Ref<T>', 'holder': 'H<T>', 'keeper': 'L<T>', 'nested': 'H<L<T>>', 'pair': '([T], usize)', 'both': 'B<T>'}
READ = {'one': ['b'], 'list': ['b[0]', 'b[b.len - 1]'], 'view': ['b'], 'array': ['b[1]', 'b[0]'], 'cell': ['b.get()'], 'holder': ['b.x'], 'keeper': ['b.l[0]'], 'nested': ['b.x.l[1]'], 'pair': ['b.0[b.1]'], 'both': ['b.x', 'b.l[0]']}
MAKE = {'one': '{0}', 'list': '[{0}, {0}]', 'view': '{0}', 'array': '[{0}, {0}]', 'cell': 'Ref.new({0})', 'holder': 'H {{ x: {0} }}', 'keeper': 'L {{ l: [{0}, {0}] }}', 'nested': 'H {{ x: L {{ l: [{0}, {0}] }} }}', 'pair': '([{0}, {0}], 1)', 'both': 'B {{ l: [{0}, {0}], x: {0} }}'}
TYPES = {
    'str': ('str', '""', 'own[..]', 'let {0} = "a text of {{9u32}}".to_string()', '{0}'),
    'V': ('V', 'V { a: [0; 4], s: [] }', 'V { a: [7; 4], s: own.bytes() }', 'let {0} = "a text of {{9u32}}".to_string()', '{0}.s.len'),
    'Ref': ('Ref<str>', 'Ref.new("")', 'Ref.new(own[..])', 'let {0} = "a text of {{9u32}}".to_string()', '{0}.get()'),
}


def program(seed):
    r = random.Random(seed)
    kind = r.choice(list(TYPES))
    ty, init, value, own, show = TYPES[kind]
    out, bound = [HEAD], r.choice(['', '', '', ' + Mark', ' + Same', ' + Same'])
    own = own.format('own')
    n = r.randint(1, 4)
    forms, traits, gave = [], [], False
    for k in range(n):
        form = r.choice(list(FORMS))
        forms.append(form)
        read = r.choice(READ[form])
        for _ in range(r.randint(0, 2)):
            read = r.choice(['pass({0})', '({0})']).format(read)
        if 'Same' in bound and r.random() < 0.6:
            read += '.same()'
            traits.append('same')
        lines = []
        if r.random() < 0.3:
            lines.append(f'let x = {read}')
            read = 'x'
        cell = r.choice(['c', 'c', 'passed(c)', 'S { c }.c'])
        if r.random() < 0.15:
            lines.append(f'let d = {cell}')
            cell = 'd'
        if k == 0:
            lines.append(f'{cell}.set({read})')
        else:
            arg = MAKE[forms[k - 1]].format(read)
            if r.random() < 0.3:
                lines.append(f'let y{": ([T], usize)" if forms[k - 1] == "pair" else ""} = {arg}')
                arg = 'y'
            lines.append(f'f{k - 1}({cell}, {arg})')
        link = ' from b' if r.random() < 0.85 else ''
        out.append(f'fn f{k}<T: Copy{bound}>(c: Ref<T>{link}, b: {FORMS[form]}) needs Alloc {{ ' + '; '.join(lines) + ' }')
    last = MAKE[forms[-1]]
    if r.random() < 0.2:
        out.append(f'fn g<T: Copy{bound}, G: Gives<T>>(c: Ref<T> from b, b: G) needs Alloc {{ f{n - 1}(c, {last.format("b.give()")}) }}')
        gave, last = True, '{0}'
    top = 'g' if gave else f'f{n - 1}'
    way = r.choice(['param', 'param', 'param', 'param', 'local', 'arena', 'temporary', 'before', 'value'])
    link = ' from own' if r.random() < 0.85 else ''
    call = f'{top}(c, {last.format(value)})'
    fill = {
        'param': f'fn fill(c: Ref<{ty}>{link}, own: str) needs Alloc {{ {call} }}',
        'local': f'fn fill(c: Ref<{ty}>, k: str) needs Alloc {{ {own}; {call} }}',
        'arena': f'fn fill(c: Ref<{ty}>{link}, own: str) needs Alloc {{ provide Alloc = Arena(1.kib); {top}(c, {last.format(value.replace("own", "own.to_string().leak()"))}) }}',
        'temporary': f'fn fill(c: Ref<{ty}>, k: str) needs Alloc {{ {top}(c, {last.format(value.replace("own", "k.to_string()"))}) }}',
        'before': f'fn fill(c: Ref<{ty}>{link}, own: str) needs Alloc {{ let v = {value}; {top}(c, {last.format("v")}) }}',
        'value': f'fn fill(c: Ref<{ty}> from v, v: {ty}) needs Alloc {{ {top}(c, {last.format("v")}) }}',
    }[way]
    out.append(fill)
    given = value if way == 'value' else 'own'
    out.append(f'fn work(own: str) needs Alloc, Out {{\n    let c = Ref.new({init})\n    fill(c, {given})\n    let z = "something else {{3u32}}".to_string()\n    let x = c.get()\n    Out.println("{{{show.format("x")}}} {{z.len}}")\n}}')
    out.append(f'fn main() needs Out {{\n    provide Alloc = Heap {{}}\n    {own}\n    work(own)\n}}')
    looks = kind == 'V' and (gave or traits)
    wrong = way in ('local', 'arena', 'temporary') or looks
    says = {'str': 'a text of 9 16', 'V': None, 'Ref': 'a text of 9 16'}[kind]
    return '\n'.join(out) + '\n', 'wrong' if wrong else 'right', says, (kind, way, bound.strip(' +') or '-', 'gives' if gave else '-', n)


def run(tool, path):
    x = subprocess.run([tool, 'run', '--interp', '--no-cache', str(path)], capture_output=True, text=True, errors='replace', stdin=subprocess.DEVNULL, timeout=60)
    text = x.stdout + x.stderr
    codes = sorted({l.split('error ')[1][:5] for l in text.splitlines() if ': error E' in l})
    return ('refused', codes, text) if codes else (x.returncode, [], x.stdout if x.returncode == 0 else text)


def one(folder, seed):
    s, kind, says, about = program(seed)
    path = folder / f'{seed}.dream'
    path.write_text(s)
    a = run(NEW, path)
    b = run(OLD, path) if OLD else None
    path.unlink()
    return seed, kind, says, about, a, b


def main():
    if sys.argv[1] == 'show':
        return print(program(int(sys.argv[2]))[0])
    first, count = int(sys.argv[1]), int(sys.argv[2])
    folder = pathlib.Path(tempfile.mkdtemp(prefix='dream-handed-on-'))
    seen, old, odd, bad, codes = collections.Counter(), collections.Counter(), collections.Counter(), [], collections.Counter()
    with cf.ThreadPoolExecutor(int(os.environ.get('JOBS') or 5)) as pool:
        for seed, kind, says, about, a, b in pool.map(lambda s: one(folder, s), range(first, first + count)):
            seen[kind, 'refused' if a[0] == 'refused' else 'accepted'] += 1
            if b:
                old[kind, 'refused' if b[0] == 'refused' else 'accepted'] += 1
            if a[0] == 'refused':
                codes[kind, *a[1]] += 1
                if kind == 'right':
                    odd[about[:4]] += 1
                if set(a[1]) - {'E0520', 'E0505', 'E0504', 'E0502', 'E0506'}:
                    bad.append((seed, 'broken', a[1]))
            elif a[0] != 0 or kind == 'wrong' or (says and a[2].strip() != says):
                bad.append((seed, kind, a[0], a[2].strip()[-120:], about))
    shutil.rmtree(folder)
    print('now', dict(seen), 'before', dict(old))
    print('codes', dict(codes))
    print('right refused', odd.most_common(8))
    for x in bad[:12]:
        print(*x)
    print(len(bad), 'to look at')
    sys.exit(bool(bad))


if __name__ == '__main__':
    main()
