import collections, concurrent.futures as cf, itertools, os, pathlib, re, subprocess, sys, tempfile
os.environ.setdefault('DREAM_VERIFY', '1')
ROOT = pathlib.Path(__file__).resolve().parents[2]
NEW = os.environ.get('DREAM', str(ROOT / 'target/release/dream'))
D = pathlib.Path(tempfile.gettempdir()) / f'givers{os.getpid()}'
CASES = 40
HEAD = '''use std.alloc.Arena
use std.refs.Ref
struct Node { n: usize, next: Ref<Node>? = None }
'''
CELLS = {
    'cells': ('Ref<Ref<usize>>', '{a}.set({b}.get())', '{a}.set(Ref.new({b}.get().get()))', 'Ref.new(Ref.new(5usize))'),
    'node': ('Ref<Node>', '{a}.next = Some({b})', '{a}.n = {b}.n', 'Ref.new(Node { n: 5 })'),
    'text': ('Ref<str>', '{a}.set({b}.get())', '{a}.set("of its own")', 'Ref.new(own[..])'),
}
GIVERS = {
    'fn': ('', 'fn(usize) -> C', 'f(0)', 'f(1)', '', 'mut |i| if i == 0 { c1 } else { c2 }'),
    'move fn': ('', 'move fn(usize) -> C', 'f(0)', 'f(1)', '', 'mut move |i| if i == 0 { c1 } else { c2 }'),
    'fn of a list': ('', 'fn() -> [C]', 'f()[0]', 'f()[1]', 'let l = [c1, c2]', 'mut || l'),
    'fn of an option': ('', 'fn(usize) -> C?', '(f(0) else { return })', '(f(1) else { return })', '', 'mut |i| if i == 0 { Some(c1) } else { Some(c2) }'),
    'fn of a pair': ('', 'fn() -> (C, C)', 'f().0', 'f().1', '', 'mut || (c1, c2)'),
    'fn that changes': ('', 'fn() -> C', 'f()', 'f()', 'var n = 0', 'mut || { n += 1; if n == 1 { c1 } else { c2 } }'),
    'struct': ('struct S { f: move fn(usize) -> C }', 'S', '(f.f)(0)', '(f.f)(1)', 'var s = S { f: move |i| if i == 0 { c1 } else { c2 } }', 'mut s'),
    'deep struct': ('struct T { f: move fn(usize) -> C }\nstruct S { t: (usize, T) }', 'S', '(f.t.1.f)(0)', '(f.t.1.f)(1)', 'var s = S { t: (1, T { f: move |i| if i == 0 { c1 } else { c2 } }) }', 'mut s'),
    'bound': ('struct S { a: C, b: C }\ntrait T { fn give(mut self, i: usize) -> C from self }\nimpl T for S { fn give(mut self, i: usize) -> C from self { if i == 0 { self.a } else { self.b } } }', 'G: T', 'f.give(0)', 'f.give(1)', 'var s = S { a: c1, b: c2 }', 'mut s'),
    'bound, read': ('struct S { a: C, b: C }\ntrait T { fn give(self, i: usize) -> C from self }\nimpl T for S { fn give(self, i: usize) -> C from self { if i == 0 { self.a } else { self.b } } }', 'G: T', 'f.give(0)', 'f.give(1)', 'var s = S { a: c1, b: c2 }', 'mut s'),
    'bound, fn': ('struct S { f: move fn(usize) -> C }\ntrait T { fn give(mut self, i: usize) -> C from self }\nimpl T for S { fn give(mut self, i: usize) -> C from self { (self.f)(i) } }', 'G: T', 'f.give(0)', 'f.give(1)', 'var s = S { f: move |i| if i == 0 { c1 } else { c2 } }', 'mut s'),
    'any': ('struct S { a: C, b: C }\ntrait T { fn give(mut self, i: usize) -> C from self }\nimpl T for S { fn give(mut self, i: usize) -> C from self { if i == 0 { self.a } else { self.b } } }', 'any T', 'f.give(0)', 'f.give(1)', 'var s = S { a: c1, b: c2 }', 'mut s'),
    'any, boxed': ('struct S { a: C, b: C }\ntrait T { fn give(mut self, i: usize) -> C from self }\nimpl T for S { fn give(mut self, i: usize) -> C from self { if i == 0 { self.a } else { self.b } } }', 'any T', 'f.give(0)', 'f.give(1)', 'var s: Box<any T> = Box.new(S { a: c1, b: c2 })', 'mut s'),
    'any, in a list': ('struct S { a: C, b: C }\ntrait T { fn give(mut self, i: usize) -> C from self }\nimpl T for S { fn give(mut self, i: usize) -> C from self { if i == 0 { self.a } else { self.b } } }', 'any T', 'f.give(0)', 'f.give(1)', 'var s: Vec<Box<any T>> = Vec.new()\n    s.push(Box.new(S { a: c1, b: c2 }))', 'mut s[0]'),
    'any, fn': ('struct S { f: move fn(usize) -> C }\ntrait T { fn give(mut self, i: usize) -> C from self }\nimpl T for S { fn give(mut self, i: usize) -> C from self { (self.f)(i) } }', 'any T', 'f.give(0)', 'f.give(1)', 'var s = S { f: move |i| if i == 0 { c1 } else { c2 } }', 'mut s'),
    'iter': ('', 'Iter<C>', '(f.next() else { return })', '(f.next() else { return })', 'var s = [c1, c2].iter()', 'mut s'),
    'iter, mapped': ('', 'Iter<C>', '(f.next() else { return })', '(f.next() else { return })', 'var s = (0..2usize).map(|i| if i == 0 { c1 } else { c2 })', 'mut s'),
    'iter, written': ('fn all(a: C, b: C) -> Iter<C> from (a, b) {\n    yield a\n    yield b\n}', 'Iter<C>', '(f.next() else { return })', '(f.next() else { return })', 'var s = all(c1, c2)', 'mut s'),
    'iter, bound': ('', 'G: Iter<C>', '(f.next() else { return })', '(f.next() else { return })', 'var s = [c1, c2].iter()', 'mut s'),
    'list': ('', 'Vec<C>', 'f[0]', 'f[1]', 'var s = [c1, c2].to_vec()', 'mut s'),
    'fields': ('struct S { a: C, b: C }', 'S', 'f.a', 'f.b', 'var s = S { a: c1, b: c2 }', 'mut s'),
}
USES = {
    'direct': ('', '{store}'),
    'names': ('', 'let a = {a}\n    let b = {b}\n    {store_ab}'),
    'fn': ('fn put(a: C{from_b}, b: C){needs} {{ {store_ab} }}', 'put({a}, {b})'),
    'tuple': ('', 'let n = ({a}, {b})\n    {store_n}'),
    'items': ('', 'let l = [{a}, {b}]\n    {store_l}'),
    'closure': ('', 'let a = {a}\n    let b = {b}\n    let g = || {{ {store_ab} }}\n    g()'),
    'option': ('', 'let b = Some({b})\n    let a = {a}\n    if b is Some(b) {{ {store_ab} }}'),
    'loop': ('', 'var last: C? = None\n    for _ in 0..2 {{\n        let a = {a}\n        if last is Some(b) {{ {store_ab} }}\n        last = Some({b})\n    }}'),
}
ROUTES = ('straight', 'handed on', 'by a closure', 'by a trait', 'by a trait, any', 'by a service')
AGES = ('short', 'params', 'same', 'named', 'calm')
WRONG = ('short', 'params')


def cases():
    out = []
    for case in itertools.product(CELLS, GIVERS, USES, ROUTES, AGES):
        cell, giver, use, route, age = case
        if ':' in GIVERS[giver][1] and route.startswith('by a trait'):
            continue
        if use != 'names' and route not in ('straight', 'handed on'):
            continue
        out.append(case)
    return out


def write(k, case):
    cell, giver, use, route, age = case
    C, put, calm, new = CELLS[cell]
    decl, T, a, b, made, given = GIVERS[giver]
    more, body = USES[use]
    links = age != 'calm'
    into = lambda a, b: (put if links else calm).format(a=a, b=b)
    needs = ' needs Alloc' if not links and cell == 'cells' else ''
    parts = dict(a=a, b=b, store=into(a, b), store_ab=into('a', 'b'), store_n=into('n.0', 'n.1'), store_l=into('l[0]', 'l[1]'), from_b=' from b' if links else (' from Alloc' if needs else ''), needs=needs)
    more, body = more.format(**parts), body.format(**parts)
    generic, of = ('', T) if ':' not in T else (f'<{T}>', 'G')
    s = [decl, more]
    call = f'mix({given})'
    provide = ''
    if route == 'by a trait' or route == 'by a trait, any':
        s.append(f'trait M {{ fn mix(self, mut f: {of}){needs} }}\nstruct W {{ n: usize }}\nimpl M for W {{ fn mix(self, mut f: {of}){needs} {{\n    {body}\n}} }}')
        call = f'W {{ n: 1 }}.mix({given})'
        if route.endswith('any'):
            s.append(f'fn go(m: any M, mut f: {of}){needs} {{ m.mix(mut f) }}')
            call = f'go(W {{ n: 1 }}, {given})'
        else:
            s.append(f'fn go<A: M>(m: A, mut f: {of}){needs} {{ m.mix(mut f) }}')
            call = f'go(W {{ n: 1 }}, {given})'
    elif route == 'by a service':
        if generic:
            return None
        s.append(f'service V {{ fn mix(mut f: {of}){needs} }}\nstruct W {{ n: usize }}\nimpl V for W {{ fn mix(self, mut f: {of}){needs} {{\n    {body}\n}} }}')
        provide = 'provide V = W { n: 1 }\n    '
        call = f'V.mix({given})'
    else:
        s.append(f'fn mix{generic}(mut f: {of}){needs} {{\n    {body}\n}}')
        if route == 'handed on':
            s.append(f'fn outer{generic}(mut f: {of}){needs} {{ mix(mut f) }}')
            call = f'outer({given})'
        elif route == 'by a closure':
            call = f'let run = || mix({given})\n    run()'
    made = made + '\n    ' if made else ''
    own = 'let own: String = "a text of {5usize}"\n    ' if cell == 'text' else ''
    room = ' needs Alloc' if giver in ('list', 'move fn', 'struct', 'deep struct', 'bound, fn', 'any, fn', 'fn of a list') else ''
    if age in ('short', 'calm'):
        text = f'fn t(c1: C{" from Alloc" if needs else ""}){needs} {{\n    '
        text += '' if needs else 'provide Alloc = Arena {}\n    '
        text += f'{own}let c2 = {new}\n    {provide}{made}{call}\n}}'
    elif age == 'params':
        text = f'fn t(c1: C, c2: C){room} {{\n    {provide}{made}{call}\n}}\nfn kept(c1: C) {{\n    provide Alloc = Arena {{}}\n    {own}let c2 = {new}\n    t(c1, c2)\n}}'
    elif age == 'named':
        text = f'fn t(c1: C from c2, c2: C from c1){room} {{\n    {provide}{made}{call}\n}}\nfn kept(own: str) needs Alloc {{ t({new}, {new}) }}'
    else:
        text = f'fn t(own: str) needs Alloc {{\n    let c1 = {new}\n    let c2 = {new}\n    {provide}{made}{call}\n}}'
    s.append(text)
    s = '\n'.join(x for x in s if x)
    s = re.sub(r'\bC\b', C, s)
    names = ('S', 'T', 'M', 'W', 'V', 'put', 'mix', 'outer', 'go', 't', 'all', 'kept')
    s = re.sub(r'(?<![.\w])(?:%s)\b(?!: )' % '|'.join(names), lambda m: f'{m[0]}{k}', s)
    s = re.sub(r'\bfn (mix\d+)(\(self|\(mut f)', lambda m: f'fn {m[1]}{m[2]}', s)
    s = s.replace('.mix(', f'.mix{k}(').replace('f.t.1', 'f.t.1').replace(f'f.t{k}', 'f.t').replace(f'{{ t{k}:', '{ t:')
    return s + '\n'


def program(all_, ks):
    s, at = HEAD, []
    for k in ks:
        begin = s.count('\n') + 1
        s += write(k, all_[k])
        at.append((begin, s.count('\n'), k))
    return s + 'fn main() { }\n', at


def judge(part):
    all_, ks = part
    path, why, left = D / f'{ks[0]}.dream', {}, list(ks)
    while left:
        s, at = program(all_, left)
        path.write_text(s)
        x = subprocess.run([NEW, 'check', '--no-cache', '-j1', str(path)], capture_output=True, text=True, timeout=120)
        said, bad = x.stdout + x.stderr, {}
        for m in re.finditer(r'^\S+?\.dream:(\d+):\d+: error (E\d+): ([^\n]*)', said, re.M):
            for a, b, k in at:
                if a <= int(m[1]) <= b and (k not in bad or not bad[k][0].startswith('E05')):
                    bad[k] = (m[2], m[3])
        if not bad:
            if x.returncode:
                why.update({k: ('????', said[:300]) for k in left})
            break
        why.update(bad)
        left = [k for k in left if k not in bad]
    path.unlink(missing_ok=True)
    return why


def main():
    D.mkdir(parents=True, exist_ok=True)
    all_ = [c for i, c in enumerate(cases()) if write(i, c)]
    if len(sys.argv) > 2 and sys.argv[1] == 'show':
        s = program(all_, [int(sys.argv[2])])[0]
        path = D / f'show{sys.argv[2]}.dream'
        path.write_text(s)
        print(all_[int(sys.argv[2])], s, sep='\n')
        x = subprocess.run([NEW, 'check', '--no-cache', str(path)], capture_output=True, text=True)
        print(x.stdout + x.stderr)
        return
    jobs = int(sys.argv[1]) if len(sys.argv) > 1 else os.cpu_count()
    step = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    picked = list(range(0, len(all_), step))
    parts = [(all_, picked[i:i + CASES]) for i in range(0, len(picked), CASES)]
    with cf.ThreadPoolExecutor(jobs) as pool:
        why = {k: w for part in pool.map(judge, parts) for k, w in part.items()}
    how, kinds, seen = collections.Counter(), collections.Counter(), {}
    for k in picked:
        cell, giver, use, route, age = all_[k]
        w = why.get(k)
        came = 'accepted' if w is None else 'refused' if w[0].startswith('E05') else 'no program'
        how[f'{"wrong" if age in WRONG else "right"} {came}'] += 1
        if age in WRONG and w is None:
            key = ('WRONG', cell, giver, route, age)
        elif w is not None and (age not in WRONG or came == 'no program'):
            key = (age, came, w[0], re.sub('`[^`]*`', '`..`', w[1])[:100])
        else:
            continue
        kinds[key] += 1
        seen.setdefault(key, []).append(k)
    print(dict(how))
    for key, n in kinds.most_common(40):
        print(n, *key, seen[key][:3])
    D.rmdir()
    sys.exit(how['wrong accepted'] > 0)


if __name__ == '__main__':
    main()
