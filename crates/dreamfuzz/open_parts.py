import concurrent.futures as cf, os, pathlib, random, resource, shutil, subprocess, sys, tempfile
os.environ.setdefault('DREAM_VERIFY', '1')
ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get('DREAM', str(ROOT / 'target/release/dream'))
JOBS = int(os.environ.get('JOBS') or 5)
D = pathlib.Path(os.environ.get('DREAM_FUZZ_KEEP') or pathlib.Path(tempfile.gettempdir()) / 'open_parts')
M = (1 << 64) - 1
TURNS, MORE = 60, 90000
ROOM = 1536 << 10
TEXT = '"the text {n} that is longer than a small one, of a part"'
LONG = 53
VIEWS = {
    'u32': ('n', 'v as u64', lambda n: n),
    'String': (TEXT, 'v.len as u64', lambda n: LONG - 1 + len(str(n)) - 0),
    'Vec<u32>': ('[n, n +% 1, n +% 2]', 'v[0] as u64 +% v[2] as u64', lambda n: 2 * n + 2),
    'Vec<String>': (f'[{TEXT}, "b".to_string()]', 'v[0].len as u64 +% v.len as u64', lambda n: LONG - 1 + len(str(n)) + 2),
    '(u32, String)': (f'(n, {TEXT})', 'v.0 as u64 +% v.1.len as u64', lambda n: n + LONG - 1 + len(str(n))),
    'String?': (f'if n % 3 == 0 {{ None }} else {{ Some({TEXT}) }}', 'if v is Some(x) { x.len as u64 } else { 5 }', lambda n: 5 if n % 3 == 0 else LONG - 1 + len(str(n))),
    'Own': (f'Own {{ name: {TEXT}, n }}', 'v.name.len as u64 +% v.n as u64', lambda n: n + LONG - 1 + len(str(n))),
    'Box<Own>': (f'Box.new(Own {{ name: {TEXT}, n }})', 'v.name.len as u64 +% v.n as u64 +% 1', lambda n: n + LONG + len(str(n))),
    'Pick': (f'if n % 2 == 0 {{ Pick.Few(n) }} else {{ Pick.Said {{ text: {TEXT} }} }}', 'match v { Few(x) => x as u64, Said { text } => text.len as u64 }', lambda n: n if n % 2 == 0 else LONG - 1 + len(str(n))),
}
WRONG = {
    'Late': ('Late.By(n)', 'match e { By(x) => x as u64 }', lambda n: n),
    'Said': (f'Said.Of {{ text: {TEXT} }}', 'match e { Of { text } => text.len as u64 }', lambda n: LONG - 1 + len(str(n))),
}
HEAD = '''struct Own { name: String, n: u32 }
enum Pick { Few(u32), Said { text: String } }
enum Late { By(u32) }
enum Said { Of { text: String } }

trait Part {
    type View
    type Trouble
    fn build(self, n: u32) -> Self.View
        needs Alloc
    fn tries(self, n: u32) -> Self.View
        needs Alloc
        fails Self.Trouble
    fn weigh(v: Self.View) -> u64
    fn wrong(e: Self.Trouble) -> u64
}
trait Whole {
    type Of: Part
    fn part(self) -> Self.Of
}
struct Held<P: Part> { part: P, view: P.View }
struct Two<P: Part> { one: Held<P>, all: Vec<P.View>, last: P.View? }
enum Way<P: Part> { Made { view: P.View }, Both(Held<P>, P.View), Nothing }
struct Around<W: Whole> { view: W.Of.View, n: u32 }

fn all_of<P: Part>(l: [P.View]) -> u64 {
    var w = 0u64
    for v in l { w +%= P.weigh(v) }
    w
}
fn in_way<P: Part>(w: Way<P>) -> u64 {
    match w {
        Made { view } => P.weigh(view)
        Both(h, v) => P.weigh(h.view) +% P.weigh(v)
        Nothing => 0
    }
}
'''
SHAPES = {
    'P.View': 'P.weigh({})',
    'Held<P>': 'P.weigh({}.view)',
    '(P.View, u64)': '(P.weigh({0}.0) +% {0}.1)',
    'P.View?': '(if {} is Some(x) {{ P.weigh(x) }} else {{ 0 }})',
    'Vec<P.View>': 'all_of<P>({}[..])',
    'Way<P>': 'in_way<P>({})',
    'Two<P>': '(P.weigh({0}.one.view) +% all_of<P>({0}.all[..]) +% (if {0}.last is Some(x) {{ P.weigh(x) }} else {{ 0 }}))',
    'u64': '{}',
}

class Fail(Exception): pass

class Maker:
    def __init__(self, r):
        self.r, self.fns, self.k = r, [], 0
    def name(self, of='a'):
        self.k += 1
        return f'{of}{self.k}'
    def view(self, fails):
        k = self.r.randint(0, 9)
        if fails and self.r.random() < .5:
            def model(i, n):
                if (n + k) % 7 == 0: raise Fail(i.wrong(n + k))
                return i.weight(n + k)
            return f'p.tries(n +% {k})?', model
        return f'p.build(n +% {k})', lambda i, n: i.weight(n + k)
    def value(self, shape, fails, depth=0):
        r = self.r
        made = [f for f in self.fns if f[1] == shape and (fails or not f[2])]
        if made and r.random() < .5:
            f, k = r.choice(made), r.randint(0, 5)
            own = 'p' if f[4] is None else 'p.copy()'
            return f'{f[0]}(p, n +% {k})' + ('?' if f[2] else ''), lambda i, n: f[3](i, n + k)
        def two(x, y): return lambda i, n: x(i, n) + y(i, n)
        v, m = self.view(fails)
        if shape == 'P.View': return v, m
        if shape == 'Held<P>': return f'Held {{ part: p, view: {v} }}', m
        if shape == '(P.View, u64)': return f'({v}, {depth + 3})', lambda i, n: m(i, n) + depth + 3
        if shape == 'P.View?':
            q = r.randint(2, 4)
            return f'if n % {q} == 0 {{ None }} else {{ Some({v}) }}', lambda i, n: 0 if n % q == 0 else m(i, n)
        if shape == 'Vec<P.View>':
            w, o = self.view(fails)
            return f'[{v}, {w}]', two(m, o)
        if shape == 'Way<P>':
            w, o = self.view(fails)
            return r.choice([(f'Way.Made {{ view: {v} }}', m), (f'Way.Both(Held {{ part: p, view: {v} }}, {w})', two(m, o)), (f'if n % 5 == 0 {{ Way.Nothing }} else {{ Way.Made {{ view: {v} }} }}', lambda i, n: 0 if n % 5 == 0 else m(i, n))])
        if shape == 'Two<P>':
            h, a = self.value('Held<P>', fails, depth + 1)
            l, b = self.value('Vec<P.View>', fails, depth + 1)
            o, c = self.value('P.View?', fails, depth + 1)
            return f'Two {{ one: {h}, all: {l}, last: {o} }}', lambda i, n: a(i, n) + b(i, n) + c(i, n)
        return 'n as u64', lambda i, n: n
    def function(self):
        r = self.r
        fails, shape = r.random() < .5, r.choice(list(SHAPES))
        lines, steps, live = ['    var w = 0u64'], [], []
        for _ in range(r.randint(0, 5)):
            s = r.choice([x for x in SHAPES if x != 'u64'])
            text, model = self.value(s, fails)
            way = r.random()
            a = self.name()
            if way < .35:
                lines += [f'    let {a}: {s} = {text}', f'    w +%= {SHAPES[s].format(a)}']
                steps.append(lambda i, n, w, model=model: w + model(i, n))
            elif way < .55:
                t2, m2 = self.value(s, fails)
                lines += [f'    var {a}: {s} = {text}', f'    w +%= {SHAPES[s].format(a)}', f'    {a} = {t2}', f'    w +%= {SHAPES[s].format(a)}']
                steps.append(lambda i, n, w, model=model, m2=m2: w + model(i, n) + m2(i, n))
            elif way < .7:
                t2, m2 = self.view(fails)
                b = self.name('l')
                lines += [f'    var {b}: Vec<P.View> = []', f'    for j in 0..3u32 {{', f'        let n = n +% j', f'        {b}.push({t2})', '    }', f'    w +%= all_of<P>({b}[..])']
                steps.append(lambda i, n, w, m2=m2: w + sum(m2(i, n + j) for j in range(3)))
            elif way < .85:
                q = r.randint(2, 5)
                lines += [f'    if n % {q} == 1 {{', f'        let {a}: {s} = {text}', f'        w +%= {SHAPES[s].format(a)}', '    }']
                steps.append(lambda i, n, w, model=model, q=q: w + (model(i, n) if n % q == 1 else 0))
            else:
                text, model = self.view(False)
                lines += [f'    let {a} = {text}', f'    let given = |x: u64| x +% P.weigh({a})', '    w = given(w)']
                steps.append(lambda i, n, w, model=model: w + model(i, n))
        name = self.name('f')
        if shape == 'u64': end, last = 'w', lambda i, n, w: w
        else:
            end, model = self.value(shape, fails)
            last = lambda i, n, w: model(i, n)
            if r.random() < .5:
                lines += [f'    let out: {shape} = {end}', '    if w == 1 { return out }']
                end = 'out'
            else: lines.append('    if w == 1 { w = 2 }')
        def model_of(i, n):
            w = 0
            for s in steps: w = s(i, n, w)
            return last(i, n, w)
        text = f'fn {name}<P: Part + Copy>(p: P, n: u32) -> {shape}\n    needs Alloc\n' + ('    fails P.Trouble\n' if fails else '') + '{\n' + '\n'.join(lines) + f'\n    {end}\n}}\n'
        self.fns.append((name, shape, fails, model_of, None))
        return text

class Impl:
    def __init__(self, view, wrong, name):
        self.view, self.err, self.name = view, wrong, name
    def weight(self, n): return VIEWS[self.view][2](n)
    def wrong(self, n): return WRONG[self.err][2](n)
    def text(self):
        made, weigh, _ = VIEWS[self.view]
        bad, wrong, _ = WRONG[self.err]
        return f'''struct {self.name} {{}}
impl Part for {self.name} {{
    type View = {self.view}
    type Trouble = {self.err}
    fn build(self, n: u32) -> {self.view}
        needs Alloc
    {{
        {made}
    }}
    fn tries(self, n: u32) -> {self.view}
        needs Alloc
        fails {self.err}
    {{
        if n % 7 == 0 {{ fail {bad} }}
        {made}
    }}
    fn weigh(v: {self.view}) -> u64 {{ {weigh} }}
    fn wrong(e: {self.err}) -> u64 {{ {wrong} }}
}}
struct W{self.name} {{}}
impl Whole for W{self.name} {{
    type Of = {self.name}
    fn part(self) -> {self.name} {{ {self.name} {{}} }}
}}
'''

def program(seed):
    r = random.Random(seed)
    m = Maker(r)
    impls = [Impl(v, r.choice(list(WRONG)), f'I{k}') for k, v in enumerate(r.sample(list(VIEWS), r.randint(1, 3)))]
    fns = ''.join(m.function() + '\n' for _ in range(r.randint(2, 6)))
    fns += '''fn around<W: Whole>(o: W, n: u32) -> Around<W>
    needs Alloc
{
    let p = o.part()
    let v = p.build(n)
    Around { view: move v, n }
}

'''
    calls, models = [], []
    for i in impls:
        for f, shape, fails, model, _ in r.sample(m.fns, min(len(m.fns), 4)):
            w = SHAPES[shape].format('x').replace('P.', f'{i.name}.').replace('<P>', f'<{i.name}>')
            if fails:
                calls.append(f'        total +%= match try {f}({i.name} {{}}, i) {{ Ok(x) => {w}, Err(e) => {i.name}.wrong(e) }}')
            else: calls.append(f'        {{\n            let x = {f}({i.name} {{}}, i)\n            total +%= {w}\n        }}')
            models.append((i, model))
        calls.append(f'        total +%= {i.name}.weigh(around(W{i.name} {{}}, i).view)')
        models.append((i, lambda i, n: i.weight(n)))
    once = 0
    for n in range(TURNS):
        for i, model in models:
            try: once += model(i, n)
            except Fail as e: once += e.args[0]
    expected = lambda turns: once * (turns // TURNS) & M
    where = r.choice(['', '    provide Alloc = Heap {}\n', '    provide Alloc = Arena {}\n'])
    needs = 'Out' if where else 'Out, Alloc'
    head = 'use std.alloc.{Arena, Heap}\n' if where else ''
    main = f'fn turns(times: u32) -> u64\n    needs Alloc\n{{\n    var total = 0u64\n    for k in 0..times {{\n        let i = k % {TURNS}\n' + '\n'.join(calls) + '\n    }\n    total\n}\n\n' + f'fn main(args: [str])\n    needs {needs}\n{{\n{where}    let times = if args.len > 1 {{ {MORE}u32 }} else {{ {TURNS} }}\n    Out.println("{{turns(times)}}")\n}}\n\ntest "all" {{ expect turns({TURNS}) == {expected(TURNS)} }}\n'
    return head + HEAD + '\n' + '\n'.join(i.text() for i in impls) + '\n' + fns + main, expected

def run(command, at):
    return subprocess.run(command, cwd=at, capture_output=True, text=True, timeout=300, env={**os.environ, 'DREAM_DIAGNOSTICS': 'text', 'DREAM_CLOSES': 'never'})

def one(seed):
    at = D / str(seed)
    shutil.rmtree(at, ignore_errors=True)
    at.mkdir(parents=True)
    text, expected = program(seed)
    (at / 'main.dream').write_text(text)
    p = run([DREAM, 'test', 'main.dream'], at)
    if p.returncode or '1 passed' not in p.stdout + p.stderr: return seed, 'test: ' + (p.stderr or p.stdout)[:900]
    for mode in ('--debug', '--release'):
        p = run([DREAM, 'build', mode, '--no-cache', 'main.dream', '-o', 'program'], at)
        if p.returncode: return seed, f'{mode}: ' + p.stderr[:900]
        for more, turns in (([], TURNS), (['more'], MORE)):
            p = subprocess.run(['./program', *more], cwd=at, capture_output=True, text=True, timeout=300, preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_AS, (ROOM, ROOM)))
            if p.returncode or p.stdout.strip() != str(expected(turns)): return seed, f'{mode}, {turns} turns in {ROOM >> 10} kB: {p.returncode}, gives {p.stdout.strip()} {p.stderr[-300:]}, wanted {expected(turns)}'
    shutil.rmtree(at, ignore_errors=True)
    return seed, None

if __name__ == '__main__':
    first, count = int(sys.argv[1]), int(sys.argv[2])
    D.mkdir(parents=True, exist_ok=True)
    wrong = 0
    with cf.ThreadPoolExecutor(JOBS) as pool:
        for seed, said in pool.map(one, range(first, first + count)):
            if said:
                wrong += 1
                if wrong <= int(os.environ.get('SHOW') or 5): print(f'seed {seed} ({D / str(seed)}):\n{said}\n', flush=True)
    print(f'{count} programs, {wrong} wrong')
    sys.exit(wrong > 0)
