import collections, concurrent.futures as cf, os, pathlib, random, re, subprocess, sys, tempfile
os.environ.setdefault('DREAM_VERIFY', '1')
ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get('DREAM', str(ROOT / 'target/fastrel/dream'))
D = pathlib.Path(tempfile.gettempdir()) / 'endless_types'
HOLDERS = ['Option', 'Vec', 'Box']


class Types:
    def __init__(self, seed):
        r = self.r = random.Random(seed)
        self.chain = r.random() < 0.4
        self.boxes = r.choice([0.15, 0.4, 0.7])
        self.structs = {}
        self.views = {}
        n = r.randint(1, 5)
        self.arity = {f'S{i}': r.choice([0, 0, 1, 1, 2]) for i in range(n)}
        for s, k in self.arity.items():
            params = ['T', 'U'][:k]
            fields = [self.field(params, 2) for _ in range(r.randint(1, 3))]
            self.structs[s] = (params, r.random() < 0.35, fields)
            self.views[s] = self.shown(params, 2) if self.chain else self.field(params, 2)

    def shown(self, params, depth):
        r = self.r
        if params and r.random() < 0.4:
            return ('param', r.choice(params))
        if depth and r.random() < 0.3:
            return ('view', self.shown(params, depth - 1 if self.chain else 0) if self.chain else self.named(params, depth - 1))
        return self.named(params, depth - 1)

    def named(self, params, depth):
        r = self.r
        s = r.choice([s for s, k in self.arity.items() if depth > 0 or k == 0 or params] or list(self.arity))
        if depth <= 0 and params:
            return ('adt', s, [('param', r.choice(params)) for _ in range(self.arity[s])])
        if depth <= -3:
            s = next((s for s, k in self.arity.items() if k == 0), s)
            if self.arity[s]:
                return ('adt', 'Leaf', [])
        return ('adt', s, [self.arg(params, depth - 1) for _ in range(self.arity[s])])

    def arg(self, params, depth):
        if params and self.r.random() < 0.5:
            return ('param', self.r.choice(params))
        return self.named(params, depth)

    def field(self, params, depth):
        r = self.r
        k = r.random()
        if k < 0.2:
            return ('num',)
        if k < 0.3 and params:
            return ('param', r.choice(params))
        if k < 0.35:
            return ('fn', ('view', ('param', r.choice(params)) if params else self.named(params, 0)))
        if k < 0.6:
            return ('view', ('param', r.choice(params)) if params and r.random() < 0.6 else self.named(params, 0))
        if k < 0.6 + 0.25 * self.boxes * 2 and depth:
            return (r.choice(HOLDERS), self.field(params, depth - 1))
        if k > 0.95 and depth:
            return ('tuple', self.field(params, depth - 1))
        return self.named(params, 0)

    def text(self, t):
        k = t[0]
        if k == 'num':
            return 'u8'
        if k == 'param':
            return t[1]
        if k == 'view':
            return self.text(t[1]) + '.View'
        if k == 'adt':
            return t[1] + (f'<{", ".join(map(self.text, t[2]))}>' if t[2] else '')
        if k == 'fn':
            return f'move fn({self.text(t[1])}?) -> u8'
        if k == 'tuple':
            return f'({self.text(t[1])}, u16)'
        return f'{k}<{self.text(t[1])}>'

    def ground(self, t, env):
        k = t[0]
        if k == 'param':
            return env[t[1]]
        if k == 'adt':
            return ('adt', t[1], tuple(self.ground(x, env) for x in t[2]))
        return (k, *(self.ground(x, env) for x in t[1:]))

    def settle(self, t, way=()):
        k = t[0]
        if k == 'view':
            of = self.settle(t[1], way)
            if of[0] != 'adt' or of[1] == 'Leaf':
                return ('num',) if of[0] != 'adt' else ('adt', 'Leaf', ())
            if of in way:
                raise Endless('value')
            if len(way) > 25 or size(of) > 3000:
                raise Endless('grows')
            return self.settle(self.ground(self.views[of[1]], dict(zip(self.structs[of[1]][0], of[2]))), way + (of,))
        if k == 'adt':
            return ('adt', t[1], tuple(self.settle(x, way) for x in t[2]))
        return (k, *(self.settle(x, way) for x in t[1:]))

    def held(self, t, behind, out):
        k = t[0]
        if k == 'adt':
            if t[1] != 'Leaf':
                out.append(t)
        elif k in ('Option', 'tuple') or behind and k in ('Vec', 'Box'):
            self.held(t[1], behind, out)

    def walk(self, start, behind):
        first = []
        self.held(self.settle(start), behind, first)
        fine, path, count = set(), [], [0]

        def go(t):
            count[0] += 1
            if t in fine:
                return
            if t in path:
                if not behind:
                    raise Endless('size')
                return
            if len(path) > 150 or size(t) > 3000 or count[0] > 4000:
                raise Endless('grows')
            path.append(t)
            params, _, fields = self.structs[t[1]]
            inside = []
            for f in fields:
                self.held(self.settle(self.ground(f, dict(zip(params, t[2])))), behind, inside)
            for x in inside:
                go(x)
            path.pop()
            fine.add(t)
        for t in first:
            go(t)

    def endless(self):
        leaves = [('adt', 'Leaf', ())] + [('adt', s, ()) for s, k in self.arity.items() if k == 0]
        leaves += [('adt', s, tuple(leaves[0] for _ in range(k))) for s, k in self.arity.items() if k]
        found = set()
        for s, (params, _, fields) in self.structs.items():
            for a in leaves:
                for b in leaves if len(params) > 1 else leaves[:1]:
                    env = dict(zip(params, (a, b)))
                    for t in [('adt', s, tuple(env[q] for q in params)), self.ground(self.views[s], env)]:
                        for behind in (False, True):
                            try:
                                self.walk(t, behind)
                            except Endless as e:
                                found.add(str(e))
        return found

    def program(self):
        out = [f'trait Shows {{ type View{": Shows" * self.chain} }}', 'struct Leaf { n: u8 }', f'impl Shows for Leaf {{ type View = {"Leaf" if self.chain else "u8"} }}']
        uses = []
        for s, (params, is_enum, fields) in self.structs.items():
            g = f'<{", ".join(q + ": Shows" for q in params)}>' if params else ''
            a = f'<{", ".join(params)}>' if params else ''
            if is_enum:
                out.append(f'enum {s}{g} {{ Off, {", ".join(f"On{i}({self.text(f)})" for i, f in enumerate(fields))} }}')
            else:
                out.append(f'struct {s}{g} {{ {", ".join(f"f{i}: {self.text(f)}" for i, f in enumerate(fields))} }}')
            out.append(f'impl{g} Shows for {s}{a} {{ type View = {self.text(self.views[s])} }}')
            uses.append(f'{s}<{", ".join("Leaf" for _ in params)}>' if params else s)
        out.append('fn none<T>(x: Option<T>) -> u8 { if x is Some(_) { 1 } else { 0 } }')
        views = ['T.View', 'T.View.View', 'T.View.View.View'] if self.chain else ['T.View']
        out += [f'fn deep{i}<T: Shows>(x: Option<T>) -> u8 {{ let k: Option<{v}> = None; none(k) }}' for i, v in enumerate(views)]
        out.append('fn main() needs Alloc, Out {')
        for i, u in enumerate(uses):
            deep = ' '.join(f'{{deep{k}(x{i})}}' for k in range(len(views)))
            out.append(f'    let x{i}: Option<{u}> = None\n    let y{i}: Vec<{u}> = []\n    let z{i}: Option<{u}.View> = None\n    Out.println("{{none(x{i})}} {{y{i}.len}} {{none(z{i})}} DEEP")'.replace('DEEP', deep))
        return '\n'.join(out + ['}', ''])


def size(t):
    n = 1
    work = [t]
    while work and n < 4000:
        x = work.pop()
        n += 1
        work.extend(y for part in x[1:] for y in (part if isinstance(part, tuple) and part and isinstance(part[0], tuple) else [part]) if isinstance(y, tuple) and y)
    return n


class Endless(Exception):
    pass


def case(seed):
    t = Types(seed)
    text = t.program()
    f = D / f'{seed}.dream'
    f.write_text(text)
    endless = t.endless()
    how = ['run', '--debug'] if seed % 4 == 1 else ['run']
    try:
        r = subprocess.run([DREAM, *how, str(f)], capture_output=True, text=True, timeout=20, cwd=D)
    except subprocess.TimeoutExpired:
        return 'HANGS', seed, ''
    said = r.stdout + r.stderr
    codes = sorted(set(re.findall(r'error (E\d+)', said)))
    if r.returncode < 0 or 'overflow' in said or 'panicked' in said or 'SIGSEGV' in said or r.returncode > 1:
        return 'CRASHES', seed, said[-200:]
    if 'E0234' in codes:
        kind = 'refused' if endless else 'REFUSED WITHOUT NEED' 
        return kind, seed, re.search(r'error E0234: (.*)', said)[1]
    if codes:
        return 'other error', seed, re.search(r'error (E.*)', said)[1]
    if r.returncode:
        return 'FAILS', seed, said[-200:]
    return 'ACCEPTED' if endless & {'size', 'value'} else 'accepted, grows' if endless else 'accepted', seed, ''


if __name__ == '__main__':
    first, n, jobs = (int(x) for x in (sys.argv[1:] + ['1', '2000', '8'][len(sys.argv) - 1:]))
    D.mkdir(exist_ok=True)
    seen, shown = collections.Counter(), collections.defaultdict(list)
    with cf.ProcessPoolExecutor(jobs) as ex:
        for kind, seed, why in ex.map(case, range(first, first + n), chunksize=8):
            key = kind if kind in ('accepted', 'refused') else f'{kind}: {re.sub(r"`[^`]*`", "..", why)[:110]}'
            seen[key] += 1
            shown[key].append(seed)
            if kind in ('accepted', 'refused'):
                (D / f'{seed}.dream').unlink()
    for key, k in seen.most_common():
        print(k, key, shown[key][:4] if key not in ('accepted', 'refused') else '')
