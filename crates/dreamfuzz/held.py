import collections
import concurrent.futures
import os
import pathlib
import random
import re
import shutil
import subprocess
import sys
import tempfile

import unnamed
os.environ.setdefault('DREAM_VERIFY', '1')

DREAM = os.environ.get('DREAM') or str(pathlib.Path(__file__).resolve().parents[2] / 'target/fastrel/dream')
KEEP = pathlib.Path(tempfile.gettempdir()) / 'dreamfuzz-held'
HEAD = """use std.alloc.{Arena, Heap}
use guard.Guard
struct Pair { a: String, b: Vec<usize> }
struct Held<F> { f: F, name: String }
struct Bare<F> { n: usize, f: F }
enum Way<F> { Has(F), Two { f: F, s: String }, Not }
struct Bad { s: String, n: usize }
fn text(n: usize) -> String needs Alloc { "a text that is number {n}" }
fn ones(n: usize) -> Vec<usize> needs Alloc { var v: Vec<usize> = []; for i in 0..n { v.push(i + 1) }; v }
fn pair(n: usize) -> Pair needs Alloc { Pair { a: text(n), b: ones(n) } }
fn some(n: usize) -> String? needs Alloc { Some(text(n)) }
fn texts(n: usize) -> Vec<String> needs Alloc { var v: Vec<String> = []; for i in 0..n { v.push(text(i)) }; v }
fn junk() -> usize needs Alloc { let a = "zzzzzzzzzzzzzzzzzzzzzzzzzz{7usize}"; let b: Vec<usize> = [99, 98, 97, 96]; let c = texts(2); (a.len + b.len + c.len) - 33 }
fn all_of(v: Vec<usize>) -> usize { var s = 0usize; for x in v { s += x }; s }
fn sum_of(s: String) -> usize { var t = 0usize; for b in s.bytes() { t = t *% 3 +% b as usize }; t % 1000 }
fn pair_of(p: Pair) -> usize { sum_of(p.a) + all_of(p.b) }
fn some_of(s: String?) -> usize { match s { Some(x) => sum_of(x), None => 5 } }
fn texts_of(v: Vec<String>) -> usize { var s = 0usize; for x in v { s += sum_of(x) }; s }
fn eat_s(move s: String) -> usize { sum_of(s) }
fn eat_v(move v: Vec<usize>) -> usize { all_of(v) }
fn eat_p(move p: Pair) -> usize { pair_of(p) }
fn eat_o(move o: String?) -> usize { some_of(o) }
fn eat_t(move v: Vec<String>) -> usize { texts_of(v) }
fn runs(f: fn() -> usize) -> usize { f() }
fn runs_mut(mut f: fn() -> usize) -> usize { f() + f() }
fn takes<F: move fn() -> usize>(move f: F) -> usize { f() + f() }
fn drops<F: move fn() -> usize>(move f: F, really: bool) -> usize { if really { f() } else { 0 } }
fn passes<F: move fn() -> usize>(move f: F) -> F { move f }
"""


def sum_of(b):
    t = 0
    for c in b:
        t = (t * 3 + c) % (1 << 64)
    return t % 1000


def text(n):
    return sum_of(f'a text that is number {n}'.encode())


def ones(n):
    return n * (n + 1) // 2


KIND = {'s': ('String', lambda n: f'text({n})', 'sum_of', 'eat_s', text, lambda n: len(f'a text that is number {n}'), '{}.len'), 'v': ('Vec<usize>', lambda n: f'ones({n})', 'all_of', 'eat_v', ones, lambda n: n, '{}.len'), 'p': ('Pair', lambda n: f'pair({n})', 'pair_of', 'eat_p', lambda n: text(n) + ones(n), lambda n: n, '{}.b.len'), 'o': ('String?', lambda n: f'some({n})', 'some_of', 'eat_o', text, lambda n: len(f'a text that is number {n}'), '(match {} {{ Some(x) => x.len, None => 0 }})'), 't': ('Vec<String>', lambda n: f'texts({n})', 'texts_of', 'eat_t', lambda n: sum((text(i) for i in range(n))), lambda n: n, '{}.len')}


class Gen:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.c = 0

    def n(self, p):
        self.c += 1
        return f'{p}{self.c}'

    def owner(self, out, ind, var=False):
        k = self.r.choice('ssvvpot')
        n = self.r.randint(1, 6)
        x = self.n('o')
        out.append(f'''{ind}{('var' if var else 'let')} {x} = {KIND[k][1](n)}''')
        return (x, k, n)

    def look(self, o):
        x, k, n = o
        K = KIND[k]
        return self.r.choice([(f'{K[2]}({x})', K[4](n)), (K[6].format(x), K[5](n))])

    def program(self):
        names = []
        fns = []
        for t in range(6):
            body, exp = self.fn(t)
            fns.append(body)
            names.append(exp)
        src = HEAD + '\n'.join(fns)
        for t, e in enumerate(names):
            src += f'\ntest "{t}" {{\nlet a = {{ provide Alloc = Arena {{}}\ncalled{t}() }}\nlet b = {{ provide Alloc = Heap {{}}\ncalled{t}() }}\nlet c = {{ provide Alloc = Guard {{}}\ncalled{t}() }}\nlet d = called{t}()\nexpect a == {e}\nexpect b == {e}\nexpect c == {e}\nexpect d == {e}\n}}\n'
        return src

    def fn(self, t):
        self.fails = self.r.random() < 0.35
        out = []
        tot = 0
        ind = '    '
        outer = []
        for _ in range(self.r.randint(1, 3)):
            outer.append(self.owner(out, ind))
        turns = self.r.choice([0, 0, 1, 2, 3])
        out.append(f'{ind}var sum = 0usize')
        acts = self.r.randint(1, 3)
        state = dict(done=None)
        if turns:
            out.append(f'{ind}for i in 0..{turns}usize {{')
            blocks = [self.act(outer, ind * 2, looped=True) for _ in range(acts)]
            for b in blocks:
                out += b[0]
            out.append(f'{ind}}}')
            stop = False
            for i in range(turns):
                for b in blocks:
                    v, how = b[1](i)
                    tot += v
                    if how in ('break', 'return', 'fail'):
                        stop = how
                        break
                    if how == 'continue':
                        break
                if stop:
                    break
            if stop in ('return', 'fail'):
                state['done'] = stop
        else:
            for _ in range(acts):
                b = self.act(outer, ind, looped=False)
                out += b[0]
                if state['done']:
                    continue
                v, how = b[1](0)
                tot += v
                if how in ('return', 'fail'):
                    state['done'] = how
        extra = JUNK
        out.append(f'{ind}sum += junk()')
        for o in outer:
            out.append(f'{ind}sum += {KIND[o[1]][2]}({o[0]})')
            extra += KIND[o[1]][4](o[2])
        out.append(f'{ind}sum')
        res = tot + extra if not state['done'] else tot + (1000 if state['done'] == 'return' else 5000)
        f = f'fn case{t}() -> usize\n    needs Alloc\n' + ('    fails Bad\n' if self.fails else '') + '{\n' + '\n'.join(out) + '\n}\n'
        if self.fails:
            f += f'fn called{t}() -> usize needs Alloc {{ case{t}() catch {{ Bad {{ s, n }} => n + 5000 + s.len - 24 }} }}\n'
        else:
            f += f'fn called{t}() -> usize needs Alloc {{ case{t}() }}\n'
        return (f, res)

    def act(self, outer, ind, looped):
        r = self.r
        out = []
        I = ind + '    '
        out.append(f'{ind}{{')
        own = None
        o = r.choice(outer)
        expr, val = self.look(o)
        mode = r.choice(['look', 'look', 'own', 'both', 'up', 'change', 'nested'])
        single = False
        muts = False
        if mode in ('own', 'both', 'up', 'nested'):
            own = self.owner(out, I)
        if mode == 'look':
            clo = f'|| {{ {expr} }}'
            f = lambda k: val
        elif mode == 'own':
            e, v = self.look(own)
            clo = f'move || {{ {e} }}'
            f = lambda k: v
        elif mode == 'both':
            e, v = self.look(own)
            h = self.n('h')
            out.append(f'{I}let {h} = {expr}')
            clo = f'move || {{ {e} + {h} }}'
            f = lambda k: v + val
        elif mode == 'up':
            single = True
            clo = f'move || {{ {KIND[own[1]][3]}(move {own[0]}) }}'
            f = lambda k: KIND[own[1]][4](own[2])
        elif mode == 'nested':
            e, v = self.look(own)
            g = self.n('g')
            out.append(f'''{I}{r.choice(['let', 'var'])} {g} = || {{ {expr} + 1 }}''')
            clo = f'|| {{ {g}() + {e} }}'
            f = lambda k: val + 1 + v
        else:
            muts = True
            c = self.n('m')
            n = r.randint(0, 3)
            out.append(f'{I}var {c} = ones({n})')
            clo = f'|| {{ {c}.push(1); {c}.len + {expr} }}'
            f = lambda k, n=n: n + k + val
        hold = r.choice(['let', 'var', 'tuple', 'struct', 'bare', 'some', 'array', 'way', 'two', 'block', 'deep', 'branch', 'match', 'pass'])
        if muts:
            hold = r.choice(['var', 'var', 'block'])
        if single:
            hold = r.choice(['let', 'var', 'tuple', 'struct', 'some', 'way', 'block'])
        owned = mode in ('own', 'both')
        if hold == 'pass' and (not owned):
            hold = 'branch'
        x = self.n('f')
        kw = 'var' if muts else r.choice(['let', 'var'])
        call = None
        if hold in ('let', 'var'):
            out.append(f'{I}{kw} {x} = {clo}')
            call = f'{x}'
        elif hold == 'tuple':
            out.append(f'''{I}{kw} {x} = ({clo}, {r.choice(['7usize', 'text(3)'])})''')
            call = f'({x}.0)'
        elif hold == 'struct':
            out.append(f'{I}{kw} {x} = Held {{ f: {clo}, name: text(4) }}')
            call = f'({x}.f)'
        elif hold == 'bare':
            out.append(f'{I}{kw} {x} = Bare {{ n: 3, f: {clo} }}')
            call = f'({x}.f)'
        elif hold == 'array':
            out.append(f'{I}{kw} {x} = [{clo}]')
            call = f'({x}[0])'
        elif hold == 'some':
            out.append(f'{I}{kw} {x} = Some({clo})')
            call = 'match'
        elif hold == 'way':
            out.append(f'{I}{kw} {x} = Way.Has({clo})')
            call = 'way'
        elif hold == 'two':
            out.append(f'{I}{kw} {x} = Way.Two {{ f: {clo}, s: text(2) }}')
            call = 'two'
        elif hold == 'block':
            y = self.n('y')
            out.append(f'{I}{kw} {x} = {{\n{I}    let {y} = {clo}\n{I}    move {y}\n{I}}}')
            call = x
        elif hold == 'deep':
            y = self.n('y')
            out.append(f'{I}let {y} = {clo}\n{I}{kw} {x} = || {{ {y}() }}')
            call = x
        elif hold == 'branch':
            y = self.n('y')
            out.append(f'''{I}let {y} = {clo}\n{I}{kw} {x} = if sum % 2 < 2 {{ move {y} }} else {{ {('return 0' if not self.fails else 'return 0')} }}''')
            call = x
        elif hold == 'match':
            y = self.n('y')
            out.append(f'''{I}{kw} {x} = match {outer[0][0] and '1usize'} {{ 1 => {clo}, _ => return 0 }}''')
            call = x
        elif hold == 'pass':
            out.append(f'{I}{kw} {x} = passes({clo})')
            call = x
        plan = []
        leave = None
        if r.random() < 0.45:
            c = ['return']
            if looped:
                c += ['break', 'continue', 'break', 'continue']
            if self.fails:
                c += ['fail', 'fail']
            leave = r.choice(c)
        when = r.randint(0, 2) if looped else 0
        early = r.random() < 0.5

        def leaving():
            cond = f'i == {when}' if looped else 'sum < 1000000'
            w = {'return': 'return sum + 1000', 'break': 'break', 'continue': 'continue', 'fail': 'fail Bad { s: text(10), n: sum }'}[leave]
            out.append(f'{I}if {cond} {{ {w} }}')
        if leave and early:
            leaving()
        uses = 1 if single else r.randint(0, 3)
        if single and r.random() < 0.4:
            uses = 0
        moved = False
        steps = []
        for u in range(uses):
            if call in ('match', 'way', 'two'):
                pat = {'match': 'Some(g)', 'way': 'Has(g)', 'two': 'Two { f: g, s }'}[call]
                mv = 'move ' if single else ''
                add = ' + s.len - 23' if call == 'two' else ''
                out.append(f'{I}sum += match {mv}{x} {{ {pat} => g(){add}, _ => 0 }}')
                steps.append(1)
            elif single:
                if hold in ('let', 'var', 'block', 'pass'):
                    out.append(f'{I}sum += {x}()')
                else:
                    out.append(f'''{I}sum += {('(move ' + call[1:] + '()' if True else '')}''')
                steps.append(1)
            else:
                how = r.choice(['call', 'call', 'runs', 'takes', 'moved'] if owned and hold != 'deep' else ['call', 'runs']) if hold in ('let', 'var', 'block', 'deep', 'branch', 'match', 'pass') else 'call'
                if muts:
                    how = r.choice(['call', 'runs_mut'])
                if how == 'takes' and u < uses - 1:
                    how = 'call'
                if how == 'moved' and u < uses - 1:
                    how = 'call'
                if how == 'call':
                    out.append(f'{I}sum += {call}()')
                    steps.append(1)
                elif how == 'runs':
                    out.append(f'{I}sum += runs({x})')
                    steps.append(1)
                elif how == 'runs_mut':
                    out.append(f'{I}sum += runs_mut(mut {x})')
                    steps.append(2)
                elif how == 'takes':
                    out.append(f'{I}sum += takes(move {x})')
                    steps.append(2)
                else:
                    b = r.choice([True, False])
                    out.append(f'{I}sum += drops(move {x}, {str(b).lower()})')
                    steps.append(int(b))
            if r.random() < 0.4:
                out.append(f'{I}sum += junk()')
                steps.append('j')
        if leave and (not early):
            leaving()
        out.append(f'{ind}}}')

        def run(i):
            go = leave and (not looped or i == when)
            if go and early:
                return (0, leave)
            v = 0
            k = 0
            for st in steps:
                if st == 'j':
                    v += JUNK
                else:
                    for _ in range(st):
                        k += 1
                        v += f(k)
            return (v, leave if go else None)
        return (out, run)


JUNK = 27 + 4 + 2 - 33


def left_silently(path, said):
    of, case = {}, None
    for at, line in enumerate(path.read_text().split('\n'), 1):
        if head := re.match('fn case(\\d)', line):
            case = int(head[1])
        of[at] = case
    warned = subprocess.run([DREAM, 'check', '--leaks', str(path)], capture_output=True, text=True).stderr
    told = {of[int(m[1])] for m in re.finditer('main\\.dream:(\\d+):\\d+: warning W0526', warned)}
    return sorted({int(m[1]) for m in re.finditer('^FAILED (\\d)', said, re.M)} - told)


def judge(seed):
    home = KEEP / str(seed)
    home.mkdir(parents=True, exist_ok=True)
    (home / 'guard.dream').write_text(unnamed.GUARD)
    path = home / 'main.dream'
    path.write_text(Gen(seed).program())
    silent = []
    for how in (['test'], ['test', '-O']):
        ran = subprocess.run([DREAM, *how, str(path)], capture_output=True, text=True, timeout=120)
        said = ran.stdout + ran.stderr
        if 'error E' in said:
            return seed, 'refused', re.search('error E\\d+: [^\\n]*\\n[^\\n]*', said)[0]
        if ran.returncode == 0 and ' 0 failed' in said:
            continue
        if 'never given back' not in said or unnamed.DAMAGE.search(said):
            return seed, 'failed', '\n'.join(x for x in said.split('\n') if 'warning' not in x)[:500]
        silent = silent or left_silently(path, said)
    if silent:
        return seed, 'silent', f'tests {silent}'
    shutil.rmtree(home, ignore_errors=True)
    return seed, 'agreed', ''


if __name__ == '__main__':
    if len(sys.argv) < 3:
        sys.exit(f'usage: {pathlib.Path(sys.argv[0]).name} FIRST_SEED COUNT [JOBS]')
    a, n, j = (int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count())
    with concurrent.futures.ThreadPoolExecutor(j) as e:
        R = list(e.map(judge, range(a, a + n)))
    print(collections.Counter((h for _, h, _ in R)))
    for t, c in collections.Counter((re.sub('`[^`]*`|\\d+', '#', w) for _, h, w in R if h == 'refused')).most_common(9):
        print(c, t[:230])
    for s_, h, w in sorted((x for x in R if x[1] in ('failed', 'silent')), key=lambda x: x[1])[:8]:
        print(s_, h, w)
