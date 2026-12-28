import concurrent.futures
import collections
import json
import os
import random
import re
import shutil
import subprocess
import sys
from kinds_blocks import BLOCKS
from kinds_parts import DREAM, HANDLES, HEAD, KEEP, MODES, TRUSTED, inner, parts, whole
from kinds_written import FORMS, TYPES as WRITTEN, code, may_be_refused, refusal
os.environ.setdefault('DREAM_VERIFY', '1')
TYPES = 16
LAID_OUT = ['Tx', 'Small', 'Wide', 'Heavy', 'Slice', 'Mixed', 'Aligned', 'Lanes', 'Mid', 'Shut']
EARLY = ('E0200', 'E0208')
LENT = 12
LEAVES = [('usize', 1, lambda n: n), ('u8', 1, lambda n: n), ('i16', 1, lambda n: n), ('u64', 1, lambda n: n), ('bool', 1, lambda n: n % 2), ('char', 1, lambda n: n), ('f32', 1, lambda n: n), ('f64', 1, lambda n: n), ('()', 1, lambda n: 0), ('Empty', 1, lambda n: 0), ('str', 1, lambda n: n), ('String', 0, lambda n: n), ('any Area', 0, lambda n: n), ('move fn() -> usize', 0, lambda n: n), ('static fn() -> usize', 1, lambda n: n % 4), ('Small', 1, lambda n: n), ('Wide', 1, lambda n: n), ('Slice', 1, lambda n: n), ('Mixed', 1, lambda n: n), ('Aligned', 1, lambda n: n), ('Packed', 1, lambda n: n), ('Lanes', 1, lambda n: n), ('Bits', 1, lambda n: n), ('Simd<f32, 4>', 1, lambda n: n), ('Simd<u8, 32>', 1, lambda n: n), ('Simd<i64, 8>', 1, lambda n: n), ('Kind', 1, lambda n: n if n % 5 else 0), ('Plain', 1, lambda n: n)]
WRAPS = [('[{}]', 'yes', lambda f: f), ('[{}; 3]', 'same', lambda f: f), ('[{}; 1]', 'same', lambda f: f), ('Option<{}>', 'same', lambda f: lambda n: f(n) if n % 4 else 100), ('Vec<{}>', 'no', lambda f: f), ('Box<{}>', 'no', lambda f: f), ('(u8, {})', 'same', lambda f: lambda n: f(n) * 10 + n), ('({0}, bool, {0})', 'same', lambda f: lambda n: f(n) * 2 + n % 2), ('Duo<{}>', 'same', lambda f: f), ('Mid<{}>', 'same', lambda f: lambda n: f(n) * 10 + n), ('En<{}>', 'same', lambda f: lambda n: 200 if n % 3 == 0 else 300 + f(n) if n % 3 == 1 else 400 + f(n) * 10 + n), ('any Gives<{}>', 'no', lambda f: f)]
NOT_COPIED = ['String', 'Vec<usize>', 'Heavy', '[String; 3]', '(any Area)', 'Option<String>', '(u8, String)', 'Duo<String>', 'Vec<str>', 'Box<usize>', 'En<String>', '[Vec<u8>; 1]', '(move fn() -> usize)', 'Mid<Heavy>', 'Option<Box<str>>', '(any Gives<str>)']
IMAGES = {'Option<String>': lambda n: n if n % 4 else 100, '(u8, String)': lambda n: n * 11, 'En<String>': lambda n: 200 if n % 3 == 0 else 300 + n if n % 3 == 1 else 400 + n * 11, 'Mid<Heavy>': lambda n: n * 11, 'Option<Box<str>>': lambda n: n if n % 4 else 100}
OTHERS = [('view Handle', 'handle', 'number', lambda n: n), ('Option<view Handle>', '|n| if n == 3 { None } else { Some(handle(n)) }', '|x| if x is Some(h) { number(h) } else { 100 }', lambda n: 100 if n == 3 else n), ('Option<view String>', '|n| if n == 3 { None } else { Some(lent<String>(n)) }', '|x| if x is Some(s) { s.id() } else { 100 }', lambda n: 100 if n == 3 else n), ('Duo<view Heavy>', '|n| Duo { x: lent<Heavy>(n), y: lent<Heavy>(n) }', '|x| same(x.x.id(), x.y.id())', lambda n: n), ('[view String; 2]', '|n| [lent<String>(n), lent<String>(n)]', '|x| same(x[0].id(), x[1].id())', lambda n: n), ('[view String]', '|n| { let v: Vec<view String> = [lent<String>(n)]; v.leak() }', '|x| x[0].id()', lambda n: n), ('(view String, u8)', '|n| (lent<String>(n), n as u8)', '|x| same(x.0.id(), x.1 as usize)', lambda n: n), ('En<view Heavy>', '|n| if n > 5 { Two { a: 1, b: lent<Heavy>(n) } } else { One(lent<Heavy>(n)) }', '|x| match x { One(y) => y.id(), Two { b, .. } => b.id(), Not => 0 }', lambda n: n), ('Vec<view String>', '|n| [lent<String>(n)]', '|x| x[0].id()', lambda n: n), ('Box<view Heavy>', '|n| Box.new(lent<Heavy>(n))', '|x| x.contents().id()', lambda n: n), ('Option<view any Area>', '|n| Some(lent<any Area>(n))', '|x| if x is Some(s) { s.id() } else { 100 }', lambda n: n)]
COPIED = {'Option<view Handle>', 'fn() -> usize', 'Option<view String>', 'Duo<view Heavy>', '[view String; 2]', '[view String]', '(view String, u8)', 'En<view Heavy>', 'Option<view any Area>'}


def is_slice(t):
    return t[0] == '[' and (not re.search('; \\d+\\]$', t))


def a_type(r):
    t, c, f = r.choice(LEAVES)
    for _ in range(r.choice([0, 0, 1, 1, 1, 2, 2, 3])):
        w, k, g = r.choice(WRAPS)
        t = w.format('(' + t + ')' if ' fn' in t or t.startswith('any') else t)
        c = 1 if k == 'yes' else 0 if k == 'no' else c
        f = g(f)
    return (t, c, f)


def owned(t):
    return not re.search('\\b(str|Slice|Mixed|Kind|any|move)\\b', t) and (not re.search('\\[[^;\\[\\]]*\\]', re.sub('\\[[^\\[\\]]*; \\d\\]', 'ARR', re.sub('\\[[^\\[\\]]*; \\d\\]', 'ARR', t))))


def ids(text, f):
    while 'ID(' in text:
        m = re.search('\\bID\\(', text)
        if not m:
            break
        d, j = (1, m.end())
        while d:
            d += {'(': 1, ')': -1}.get(text[j], 0)
            j += 1
        text = text[:m.start()] + f(text[m.end():j - 1]) + text[j:]
    return text


class Gen:

    def __init__(self, seed):
        self.r = random.Random(seed)
        self.body = []
        self.val = {}
        self.opt = {}
        self.one = False
        self.want = []
        self.n = 0
        self.plain = False


    def k(self):
        return self.r.randrange(10)


    def line(self, s):
        self.body.append('    ' + s)


    def fresh(self):
        self.n += 1
        return f'r{self.n}'


    def start(self):
        r = self.r
        self.kinds = ['x', 'b', 'a', 't', 'l', 'n', 'o', 'q', 'h']
        r.shuffle(self.kinds)
        self.kinds = self.kinds[:r.randrange(3, 8)]
        if 'b' not in self.kinds:
            self.kinds.append('b')
        for k in self.kinds:
            a = [self.k() for _ in range(4)]
            if k == 'x':
                self.line(f'var x: T = MK({a[0]})')
                self.val['x'] = a[0]
            if k == 'b':
                self.line(f'var b: Duo<T> = Duo {{ x: MK({a[0]}), y: MK({a[1]}) }}')
                self.val.update({'b.x': a[0], 'b.y': a[1]})
            if k == 'a':
                self.line(f'var a: [T; 3] = [MK({a[0]}), MK({a[1]}), MK({a[2]})]')
                self.val.update({f'a[{i}]': a[i] for i in range(3)})
            if k == 't':
                self.line(f'var t: (T, u8, T) = (MK({a[0]}), 7, MK({a[1]}))')
                self.val.update({'t.0': a[0], 't.2': a[1]})
            if k == 'l':
                self.line(f'var l: Vec<T> = [MK({a[0]}), MK({a[1]}), MK({a[2]})]')
                self.val.update({f'l[{i}]': a[i] for i in range(3)})
            if k == 'n':
                self.line(f'var n: Mid<Duo<T>> = Mid {{ k: 1, v: Duo {{ x: MK({a[0]}), y: MK({a[1]}) }}, e: 5 }}')
                self.val.update({'n.v.x': a[0], 'n.v.y': a[1]})
            if k == 'o':
                self.line(f'var o: Option<T> = ' + (f'Some(MK({a[0]}))' if a[1] % 3 else 'None'))
                self.opt['o'] = a[0] if a[1] % 3 else None
            if k == 'q':
                self.line(f'var q: En<T> = ' + (f'Two {{ a: 9, b: MK({a[0]}) }}' if a[1] % 3 else 'Not'))
                self.opt['q'] = a[0] if a[1] % 3 else None
            if k == 'h':
                self.line(f'var h: any Holds<T> = Duo {{ x: MK({a[0]}), y: MK({a[1]}) }}')
                self.val['h.place()'] = a[1]
                self.hx = a[0]


    def place(self, other=None):
        c = [p for p in self.val if other is None or p.split('.')[0].split('[')[0] != other.split('.')[0].split('[')[0]]
        return self.r.choice(c) if c else None


    def shown(self, p):
        if self.r.random() < 0.15 and p != 'h.place()':
            return f'SEEN({p})'
        return f'ID({p})'


    def show(self, extra=()):
        ps = sorted(self.val)
        if len(ps) > 4:
            ps = sorted(self.r.sample(ps, 4))
        parts = [f'{{{self.shown(p)}}}' for p in ps if p != 'h.place()']
        want = [self.val[p] for p in ps if p != 'h.place()']
        self.line('Out.println("{tag} ' + ' '.join([f'{{{e}}}' for e, _ in extra] + parts) + '")')
        self.want.append([w for _, w in extra] + want)


    def set(self, p, v):
        self.val[p] = v


    def op(self):
        r = self.r
        p = self.place()
        k, j = (self.k(), self.k())
        f = self.fresh()
        ex = []
        w = r.randrange(40)
        old = self.val[p]
        T = str(r.random() < 0.5).lower()
        near = r.choice(['', '_near'])
        is_h = p == 'h.place()'
        if w == 0:
            self.line(f'{p} = MK({k})')
            self.set(p, k)
        elif w == 1:
            self.line(f'put{near}(mut {p}, MK({k}))')
            self.set(p, k)
        elif w == 2:
            self.line(f'let {f} = replace(mut {p}, MK({k}))')
            ex = [(f'ID({f})', old)]
            self.set(p, k)
        elif w == 3:
            self.line(f'let {f} = trade{near}(mut {p}, MK({k}))')
            ex = [(f'ID({f})', old)]
            self.set(p, k)
        elif w in (4, 5):
            q = self.place(p) if r.random() < 0.6 or is_h else r.choice([x for x in self.val if x != p])
            if q is None or q == p:
                return self.op()
            if q[:2] == p[:2] and p[0] in 'al':
                if p[0] == 'l':
                    self.line(f'l.swap({p[2]}, {q[2]})')
                else:
                    self.line(f'a.swap({p[2]}, {q[2]})')
            else:
                self.line(f'''{r.choice(['swap', 'turn'])}(mut {p}, mut {q})''')
            self.val[p], self.val[q] = (self.val[q], self.val[p])
        elif w == 6:
            self.line(f'first(mut b) = MK({k})')
            self.set('b.x', k)
        elif w == 7:
            self.line(f'one_of(mut b, {T}) = MK({k})')
            self.set('b.x' if T == 'true' else 'b.y', k)
        elif w == 8:
            self.line(f'let {f} = replace(mut one_of(mut b, {T}), MK({k}))')
            q = 'b.x' if T == 'true' else 'b.y'
            ex = [(f'ID({f})', self.val[q])]
            self.set(q, k)
        elif w == 9:
            self.line(f'if maybe(mut b, {T}) is Some(mut {f}) {{ {f} = MK({k}) }}')
            self.set('b.y', k if T == 'true' else self.val['b.y'])
        elif w == 10:
            self.line(f'with{near}(mut {p}, |mut {f}| {f} = MK({k}))')
            self.set(p, k)
        elif w == 11:
            self.line(f'taking(mut {p}, MK({k}), |mut {f}, move v| {f} = move v)')
            self.set(p, k)
        elif w == 12:
            self.line(f'{p} = through(MK({k}))')
            self.set(p, k)
        elif w == 13:
            self.line(f'{p} = chosen(MK({k}), MK({j}), {T})')
            self.set(p, k if T == 'true' else j)
        elif w == 14:
            self.line(f'{p} = thrown(MK({k}), {T}) catch {{ Oops {{ k, v }} => if k == 3 {{ move v }} else {{ MK(9) }} }}')
            self.set(p, k)
        elif w == 15:
            self.line(f'{p} = handed(MK({k}), {T}) else {{ MK({j}) }}')
            self.set(p, j if T == 'true' else k)
        elif w == 16:
            self.line(f'{p} = may(MK({k}), {T}) else {{ MK({j}) }}')
            self.set(p, k if T == 'true' else j)
        elif w == 17:
            self.line(f'{p} = match result(MK({k}), {T}) {{ Ok(v) => move v, Err(e) => {{ let Oops {{ v, .. }} = move e; move v }} }}')
            self.set(p, k)
        elif w == 18:
            self.line(f'for mut {f} in mut each(mut b) {{ {f} = MK({k}) }}')
            self.set('b.x', k)
            self.set('b.y', k)
        elif w == 19:
            self.line(f'for {f} in given(MK({k}), MK({j})) {{ {p} = move {f} }}')
            self.set(p, j)
        elif w == 20:
            self.line(f'''{{ defer {p} = MK({k}); {'put(mut ' + p + ', MK(' + str(j) + '))'} }}''')
            self.set(p, k)
        elif w == 21 and (not is_h):
            self.line(f'{{ let {f} = |v: usize| {p} = MK(v); {f}({j}); {f}({k}) }}')
            self.set(p, k)
        elif w == 22:
            self.line(f'{p} = made(|| MK({k}))')
            self.set(p, k)
        elif w == 23:
            self.line(f'let {f} = MK({k}); {p} = made(|| move {f})')
            self.set(p, k)
        elif w in (25, 26, 27) and self.plain:
            return self.op()
        elif w == 24 and 'h' in self.kinds:
            self.line(f'let {f} = h.change(MK({k}))')
            ex = [(f'ID({f})', self.hx)]
            self.hx = k
        elif w == 25 and 'h' in self.kinds:
            self.line(f'let {f} = change_any(mut h, MK({k})); h.turned()')
            ex = [(f'ID({f})', self.hx)]
            self.hx = self.val['h.place()']
            self.val['h.place()'] = k
        elif w == 26:
            self.line(f'{{ provide Keep<T> = Keeper {{ v: MK({k}), n: 0 }}; let {f} = Keep<T>.change(MK({j})); let g = Keep<T>.change(MK(0)); Out.println("{{tag}} {{ID({f})}} {{ID(g)}}") }}')
            self.want.append([k, j])
        elif w == 27:
            self.line(f'{{ provide Keep<T> = Keeper {{ v: MK({k}), n: 0 }}; var {f} = MK({j}); {f} = Keep<T>.turned(move {f}); Out.println("{{tag}} {{ID({f})}} {{ID(Keep<T>.turned(MK(1)))}}") }}')
            self.want.append([k, j])
        elif w == 28 and self.opt:
            o = r.choice(list(self.opt))
            pat = 'Some' if o == 'o' else 'Two'
            self.line(f'if {o} is Some(mut {f}) {{ {f} = MK({k}) }}' if o == 'o' else f'if {o} is Two {{ b: mut {f}, .. }} {{ {f} = MK({k}) }}')
            if self.opt[o] is not None and (o == 'o' or not self.one):
                self.opt[o] = k
        elif w == 29 and 'o' in self.opt:
            self.line(f'let {f} = o.insert(MK({k}))')
            ex = [(f'if {f} is Some(z) {{ ID(z) }} else {{ 700 }}', ('raw', 700) if self.opt['o'] is None else self.opt['o'])]
            self.opt['o'] = k
        elif w == 30 and 'o' in self.opt:
            self.line(f'let {f} = o.take()')
            ex = [(f'if {f} is Some(z) {{ ID(z) }} else {{ 700 }}', ('raw', 700) if self.opt['o'] is None else self.opt['o'])]
            self.opt['o'] = None
        elif w == 31 and 'q' in self.opt:
            self.line(f'''q = {('Not' if T == 'true' else f'One(MK({k}))' if k % 2 else f'Two {{ a: 1, b: MK({k}) }}')}''')
            self.opt['q'] = None if T == 'true' else k
            self.one = T != 'true' and k % 2
        elif w == 32 and self.opt:
            for o in self.opt:
                e = f'if o is Some(z) {{ ID(z) }} else {{ 700 }}' if o == 'o' else 'match q { Not => 700, One(z) => ID(z), Two { a: _, b } => ID(b) }'
                ex.append((e, ('raw', 700) if self.opt[o] is None else self.opt[o]))
        elif w == 33 and 'l' in self.kinds:
            self.line(f'l.push(MK({k})); let {f} = l.swap_remove(0)')
            ex = [(f'ID({f})', self.val['l[0]'])]
            self.val['l[0]'] = k
        elif w == 34 and 'l' in self.kinds:
            self.line(f'l.insert(1, MK({k})); let {f} = l.pop() else {{ MK(0) }}')
            ex = [(f'ID({f})', self.val['l[2]'])]
            self.val['l[2]'] = self.val['l[1]']
            self.val['l[1]'] = k
        elif w == 35 and 'l' in self.kinds:
            self.line(f'for mut {f} in mut l {{ {f} = MK({k}) }}')
            [self.set(f'l[{i}]', k) for i in range(3)]
        elif w == 36 and 'a' in self.kinds:
            self.line(f'for mut {f} in mut a {{ {f} = MK({k}) }}')
            [self.set(f'a[{i}]', k) for i in range(3)]
        elif w == 37:
            self.line(f'{{ var {f} = 0usize; while {f} < 3 {{ {p} = MK({f} + {min(k, 7)}); {f} += 1 }} }}')
            self.set(p, min(k, 7) + 2)
        elif w == 38:
            self.line(f'var {f}: T = MK({k}); swap(mut {f}, mut {p})')
            ex = [(f'ID({f})', old)]
            self.set(p, k)
        elif w == 39 and 'l' in self.kinds:
            self.line(f'at(mut l, {k % 3}) = MK({j})')
            self.set(f'l[{k % 3}]', j)
        else:
            return self.op()
        self.show(ex)


    def make(self, ops):
        self.start()
        self.show()
        for _ in range(ops):
            self.op()


def in_place(text, t):
    return re.sub('\\bT\\b', lambda m: f'({t})' if ' fn' in t or t.startswith('any') else t, text)


def rows_of(i, rows, image):
    return [f'{i} ' + ' '.join((str(x[1] if isinstance(x, tuple) else 700 if x == 700 else image(x)) for x in row)) for row in rows]


def of_trait(text):
    return ids(re.sub('\\bMK\\(', 'mk<T>(', text), lambda a: f'id_of<T>({a})')


def operations(seed, more=0, others=''):
    r = random.Random(seed)
    g = Gen(seed)
    g.make(r.randrange(5, 14) + more)
    r = random.Random(f'{seed} {others}') if others else r
    text = of_trait('\n'.join(g.body).replace('SEEN(', 'seen('))
    parts, calls, want = ([f'@noinline\nfn go<T: V>(tag: usize) needs Alloc, Out {{\n{text}\n}}'], [], [])
    for i in range(TYPES):
        t, _, image = a_type(r)
        if is_slice(t) or t.startswith('any') or r.random() < 0.7:
            calls.append(f'    go<{t}>({i})')
        else:
            parts.append(f'@noinline\nfn go_{i}(tag: usize) needs Alloc, Out {{\n{in_place(text, t)}\n}}')
            calls.append(f'    go_{i}({i})')
        want += rows_of(i, g.want, image)
    return whole(parts, calls, want)


def some_blocks(r, without=()):
    out = {}
    for kind in ('', 'c', 'o'):
        have = [x for x in BLOCKS if x[0] == kind and (not any((w in x[1] for w in without)))]
        body, rows = ([], [])
        for _, text, want in r.sample(have, min(len(have), r.randrange(3, 9))):
            k = [r.randrange(10) for _ in range(10)]
            text = re.sub('#(\\d)', lambda m: f'MK({k[int(m[1])]})', text).replace('#N', f'far({k[9]})')
            text = re.sub('\\$(\\d)', lambda m: str(k[int(m[1])]), text).replace('mk<T>(', 'MK(')
            text = inner(text, 'P', lambda a: 'row(tag, [' + ', '.join((f'({x.strip()}) as usize' for x in parts(a))) + '])')
            text = inner(text, 'MONO', lambda a: f'if {a} {{ 1usize }} else {{ 0 }}')
            body.append('    if true { ' + inner(text, 'O', lambda a: f'if {a} is Some(z) {{ ID(z) }} else {{ 700 }}') + ' }')
            ids_of = want(k)
            rows += ids_of if isinstance(ids_of[0], list) else [ids_of]
        out[kind] = ('\n'.join(body), rows)
    return out


def in_std(seed):
    r = random.Random(f'std {seed}')
    made = some_blocks(r)
    parts, calls, want = ([], [], [])
    needs = {'': 'Alloc, Out', 'c': 'Alloc, Out', 'o': 'Alloc, Out, Io'}
    bounds = {'': 'V', 'c': 'V + Copy', 'o': 'V + Owned'}
    for kind, (text, _) in made.items():
        parts.append(f'@noinline\nfn go{kind}<T: {bounds[kind]}>(tag: usize) needs {needs[kind]} {{\n{of_trait(text)}\n}}')
    for i in range(TYPES):
        t, copyable, image = a_type(r)
        for kind, (text, rows) in made.items():
            if kind == 'c' and (not copyable) or (kind == 'o' and (not owned(t))):
                continue
            if is_slice(t) or 'any' in t or r.random() < 0.6:
                calls.append(f'    go{kind}<{t}>({i})')
            else:
                parts.append(f'@noinline\nfn go{kind}_{i}(tag: usize) needs {needs[kind]} {{\n{in_place(of_trait(text), t)}\n}}')
                calls.append(f'    go{kind}_{i}({i})')
            want += rows_of(i, rows, image)
    return whole(parts, calls, want, 'Out, Io')


def lent(seed):
    r = random.Random(f'lent {seed}')
    made = some_blocks(r, ('keeping', 'Ref.new', 'move |n', 'provide'))
    g = Gen(seed)
    g.plain = True
    g.make(r.randrange(5, 12))
    given = 'tag: usize, mk: fn(usize) -> T, id: fn(T) -> usize'
    by_hand = lambda text: ids(re.sub('\\bMK\\(', 'mk(', text.replace('SEEN(', 'ID(')), lambda a: f'id({a})')
    shapes = [('go', '', '\n'.join(g.body), g.want), ('go_std', '', *made['']), ('go_copied', ': Copy', *made['c'])]
    parts = [f'@noinline\nfn {name}<T{bound}>({given}) needs Alloc, Out {{\n{by_hand(text)}\n}}' for name, bound, text, _ in shapes]
    calls, want = ([], [])
    views = [(f'view {t}', f'|n| lent<{t}>(n)', '|x| x.id()', IMAGES.get(t, lambda n: n)) for t in NOT_COPIED]
    for i, (t, make, look, image) in enumerate(r.sample(views + OTHERS, LENT)):
        for name, bound, _, rows in shapes:
            if bound and (not (t.startswith('view') or t in COPIED)):
                continue
            calls.append(f'    {name}<{t}>({i}, {make}, {look})')
            want += rows_of(i, rows, image)
    return whole(parts, calls, want)


def compiled(seed):
    text, want = operations(seed)
    text = text[text.index(HEAD) + len(HEAD):]
    text = text.replace('needs Alloc, Out', 'needs Alloc').replace('(tag: usize)', '(tag: usize, mut out: String)')
    text = re.sub(r'Out\.println\((".*?")\)(?=\s*(?:\}|\n|$))', lambda m: f'out.push_str({m[1][:-1]}\\n")', text)
    main = text.index('fn main()')
    calls = ''.join(f'    {name}({i}, mut out)\n' for name, i in re.findall(r'^    (go.*)\((\d+)\)$', text[main:], re.M))
    said = f'comptime fn said() -> String {{\n    var out = String.new()\n{calls}    out\n}}\nconst SAID: String = comptime said()\n'
    return (HEAD + text[:main] + said + 'fn main() needs Out { Out.print("{SAID}") }\n', want)


def another_layout(head, r):
    for name in r.sample(LAID_OUT, r.randrange(1, 5)):
        pad = r.choice(['pad: u8 = 1', 'pad: [u64; 5] = [7; 5]', 'pad: str = "pad"', 'pad: Option<u16> = Some(3)'])
        said = r'\1 ' + pad + r', \2 }' if r.random() < 0.5 else r'\1 \2, ' + pad + ' }'
        head, n = re.subn(r'(struct ' + name + r'(?:<T>)? \{) (.*?) \}', said, head, count=1)
        assert n == 1
    return head


def edited(seed):
    r = random.Random(f'edited {seed}')
    folder = KEEP / f'edited_{seed}'
    uses = ''.join(line + '\n' for line in HEAD.split('\n') if line.startswith('use '))
    names = ', '.join(re.findall(r'(?m)^(?:(?:foreign )?struct|enum|trait|service|fn|const) (\w+)', HEAD))
    steps = [operations(seed)] + [operations(seed, r.randrange(4), r.choice(['', 'other'])) for _ in range(3)] + [operations(seed)]
    laid = [HEAD] + [another_layout(HEAD, r) if r.random() < 0.7 else HEAD for _ in range(3)] + [HEAD]
    for mode in MODES[:2]:
        at = folder / mode.strip('-')
        at.mkdir(parents=True, exist_ok=True)
        for i, ((text, want), head) in enumerate(zip(steps, laid)):
            (at / 'shared.dream').write_text(re.sub(r'(?m)^(foreign struct|struct|enum|trait|service|fn|const) ', r'pub \1 ', head))
            (at / 'main.dream').write_text(f'{uses}use shared.{{{names}}}\n{text[text.index(HEAD) + len(HEAD):]}')
            code_of_it, said, errors = call('run', mode, str(at / 'main.dream'))
            if (code_of_it, said) != (0, want):
                more = [x for x in errors.splitlines() if 'error' in x or 'panic' in x or 'fatal' in x]
                _, clean, _ = call('run', mode, '--no-cache', str(at / 'main.dream'))
                return (f'edited_{seed}/{mode.strip("-")}/main', f'failed: {mode} differs after edit {i}', '\n'.join([f'without the cache it is {"right" if clean == want else "wrong too"}'] + more)[:900])
    shutil.rmtree(folder, ignore_errors=True)
    return (f'edited_{seed}', 'agreed after edits', '')


def call(*args):
    try:
        ran = subprocess.run([DREAM, *args], capture_output=True, text=True, errors='replace', timeout=300)
        return (ran.returncode, ran.stdout, ran.stderr)
    except subprocess.TimeoutExpired:
        return (-1, '', 'takes too long')


def runs_right(name, text, want):
    path = KEEP / f'{name}.dream'
    path.write_text(text)
    for mode in MODES:
        code_of_it, said, errors = call('run', mode, '--no-cache', str(path))
        if (code_of_it, said) != (0, want):
            more = [x for x in errors.splitlines() if 'error' in x or 'panic' in x or 'fatal' in x or ('undefined' in x)]
            other = [f'wants {a!r}, gives {b!r}' for a, b in zip(want.split('\n'), said.split('\n')) if a != b]
            return (name, 'failed: rejected' if 'error E' in errors and 'E0999' not in errors else f'failed: {mode} differs', '\n'.join(other[:2] + more)[:900])
    path.unlink()
    return (name, 'agreed', '')


def written(t):
    of = list(WRITTEN).index(t)
    return runs_right(f'written_{of}', *code([i for i in range(len(FORMS)) if refusal(i, t) is None and (not may_be_refused(i, t))], t))


def refused(t, early):
    name = f'refused_{list(WRITTEN).index(t)}_{early}'
    codes = {i: refusal(i, t) or may_be_refused(i, t) and FORMS[i][3]['strict'] for i in range(len(FORMS))}
    codes = {i: set(c.split()) for i, c in codes.items() if c and (c in EARLY) == early}
    if not codes:
        return []
    text, _ = code(list(codes), t)
    path = KEEP / f'{name}.dream'
    path.write_text(text)
    _, said, errors = call('check', '--diagnostics=json', '--no-cache', str(path))
    found, lines = collections.defaultdict(set), text.split('\n')
    for line in (said + errors).splitlines():
        if line.startswith('{') and (x := json.loads(line))['severity'] == 'error' and x.get('location'):
            above = next((lines[k] for k in range(x['location']['line'] - 1, -1, -1) if re.match(r'(fn|impl) \w+', lines[k])), '')
            found[re.match(r'(?:fn|impl) (\w+)', above)[1]].add(x['code'])
    out = []
    for i, wanted in codes.items():
        used = [f'form_{i}'] + [h for h in found if re.search(rf'\b{h}\b', FORMS[i][1])]
        got = set().union(*(found[u] for u in used))
        if got & wanted:
            out.append((name, 'refused as it should be', ''))
        elif not got and may_be_refused(i, t):
            out.append(runs_right(f'{name}_{i}', *code([i], t)))
        else:
            out.append((name, f'failed: refused with {sorted(got)}' if got else 'failed: accepted', f'form {i} of {t} wants {sorted(wanted)}'))
    if not any(x[1].startswith('failed') for x in out):
        path.unlink()
    return out


def main():
    if len(sys.argv) < 3:
        sys.exit('usage: kinds.py FIRST_SEED COUNT [JOBS]')
    first, count, jobs = (int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count())
    KEEP.mkdir(parents=True, exist_ok=True)
    (KEEP / 'handles.dream').write_text(HANDLES)
    (KEEP / 'dream.assume').write_text(''.join(f'handles.{x}\n' for x in TRUSTED))
    work = [(written, t) for t in WRITTEN]
    work += [(refused, t, early) for t in WRITTEN for early in (True, False)]
    for seed in range(first, first + count):
        work += [(lambda make, seed: runs_right(f'{make.__name__}_{seed}', *make(seed)), make, seed) for make in (operations, in_std, lent)]
        work += [(edited, seed)] if seed % 4 == 0 else [(lambda seed: runs_right(f'compiled_{seed}', *compiled(seed)), seed)] if seed % 4 == 2 else []
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        results = [x for some in pool.map(lambda w: w[0](*w[1:]), work) for x in (some if isinstance(some, list) else [some])]
    for said, n in collections.Counter((x[1] for x in results)).most_common():
        print(f'{n} times {said}')
    bad = [x for x in results if x[1].startswith('failed')]
    for name, said, more in bad[:10]:
        print(f'''{KEEP / f'{name}.dream'}: {said}\n{more}''')
    sys.exit(bool(bad))


if __name__ == '__main__':
    main()
