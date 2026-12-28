import concurrent.futures as cf, os, pathlib, random, shutil, subprocess, sys, tempfile
os.environ.setdefault('DREAM_VERIFY', '1')
ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get('DREAM', str(ROOT / 'target/release/dream'))
JOBS = int(os.environ.get('JOBS') or 5)
D = pathlib.Path(os.environ.get('DREAM_FUZZ_KEEP') or pathlib.Path(tempfile.gettempdir()) / 'nested_types')
PLAIN = ['u8', 'u32', 'i64', 'bool', 'f64', 'char', 'usize']
DECLARED = {
    'near': 'pub struct Order { n: u32 }\npub struct Pair<A, B> { a: A, b: B, pub c: Vec<Vec<A>>= [] }\npub struct Grid<T, const N: usize> { all: [T; N] }\npub enum Kind { None_, One(u32), Two { x: Order } }\npub type Orders = Vec<Order>\npub type Placed = Order\npub trait Shape { fn area(self) -> u32 }\n',
    'far': 'pub struct Order { n: u8, m: u8 }\npub struct Pair<A> { a: A }\npub struct Loop { next: Box<Loop>?, all: Vec<Vec<Loop>> }\npub enum Kind<T> { All(T) }\n',
    'deep.low': 'pub struct Order(u8, u16, u32)\npub struct Kept<T> { v: Vec<Vec<T>>, w: Box<Box<T>> }\n',
    'parcel': 'pub struct Order {}\npub struct Crate<T> { inside: Vec<Order>, of: Vec<Vec<T>>}\npub struct Loop { next: Box<Loop>? }\n',
}
SHAPES = {
    'near': {'Order': (0, 1, 0), 'Pair': (2, 3, 0), 'Kind': (0, 0, 3), 'Placed': (0, 1, 0), 'Orders': (0, 3, 0)},
    'far': {'Order': (0, 2, 0), 'Pair': (1, 1, 0), 'Loop': (0, 2, 0), 'Kind': (1, 0, 1)},
    'deep.low': {'Order': (0, 3, 0), 'Kept': (1, 2, 0)},
    'parcel': {'Order': (0, 0, 0), 'Crate': (1, 2, 0), 'Loop': (0, 1, 0)},
}
STD = {'Vec': ('std.vec', 1), 'Box': ('std.box', 1), 'Map': ('std.map', 2)}
SHOWN = '''use std.macros.{Code, Item, MacroError, Module, Parser, Span, Tokens, Type}

pub comptime fn shown(t: Type) -> String {
    var s: String = "{t.module}:{t.name}"
    if t.args.len > 0 {
        s.push_str("<")
        for a in t.args {
            s.push_str(shown(a))
            s.push_str(";")
        }
        s.push_str(">")
    }
    s
}
comptime fn row(args: [Type]) -> String {
    var s: String = ""
    for a in args {
        if s.len > 0 { s.push_str(", ") }
        s.push_str(written(a))
    }
    s
}
comptime fn declared(t: Type) -> bool { t.is_struct || t.is_enum || t.module.starts_with("std.") || t.name == "Orders" || t.name == "Shape" }
comptime fn home(t: Type) -> str {
    let at = t.module.rfind(".")
    if at is Some(n) { t.module[n + 1..] } else { t.module }
}
pub comptime fn written(t: Type) -> String {
    let inner = row(t.args)
    if declared(t) {
        return if t.args.len > 0 { "{home(t)}.{t.name}<{inner}>" } else { "{home(t)}.{t.name}" }
    }
    if t.args.len == 0 { return t.text.to_string() }
    if t.name.starts_with("move fn") {
        let last = t.args[t.args.len - 1]
        return "move fn({row(t.args[..t.args.len - 1])}) -> {written(last)}"
    }
    if t.name.starts_with("any ") { return "any {inner}" }
    if t.name.starts_with("[") {
        let size = t.text[t.text.rfind(";").unwrap()..]
        return "[{inner}{size}"
    }
    "({inner})"
}
pub comptime fn told_of(i: Item) -> String {
    var s: String = ""
    for f in i.fields {
        s.push_str("{f.name} {shown(f.ty)} {f.ty.fields.len} {f.ty.variants.len}~")
        for a in f.ty.args { s.push_str("  {a.name} {a.fields.len} {a.variants.len}~") }
    }
    s
}
pub comptime fn same_again(i: Item, generics: str, at: Span) -> Code
    fails MacroError
{
    var fields: String = ""
    var given: String = ""
    for f in i.fields {
        fields.push_str("{f.name}: {written(f.ty)}, ")
        given.push_str("{f.name}: move {f.name}, ")
    }
    var taken: String = ""
    for f in i.fields { taken.push_str("{f.name}, ") }
    let home = i.module[if i.module.rfind(".") is Some(n) { n + 1 } else { 0 }..]
    var p = Parser.new(Tokens.of("struct Again{generics} \\{ {fields}\\}", at))
    let first = p.item()?
    var q = Parser.new(Tokens.of("fn as_again{generics}(move o: {home}.Outer{generics}) -> Again{generics} \\{ let {home}.Outer \\{ {taken}\\} = move o; Again \\{ {given}\\} \\}", at))
    let second = q.item()?
    quote { $first $second }
}
comptime fn outer(name: str, at: Span) -> Item
    fails MacroError
{
    let Some(m) = Module.named(name) else { fail MacroError { msg: "no module {name}", span: at } }
    for i in m.items() {
        if i.name == "Outer" { return i }
    }
    fail MacroError { msg: "no Outer", span: at }
}
pub macro told(input: Tokens) -> Code
    fails MacroError
{
    Code.str(told_of(outer(input[0].text, input[0].span)?))
}
pub macro again(input: Tokens) -> Code
    fails MacroError
{
    same_again(outer(input[0].text, input[0].span)?, input[1].text, input[0].span)?
}
pub macro noted(args: Tokens, item: Item) -> Code { let s = told_of(item); quote { pub fn as_attribute() -> str { $s } } }
pub macro only_marked(args: Tokens, item: Item) -> Item { item }
pub macro marked_ones(input: Tokens) -> Code {
    var s: String = ""
    if Module.named(input[0].text) is Some(m) {
        for i in m.marked("only_marked") { s.push_str(told_of(i)) }
    }
    Code.str(s)
}
'''

class Types:
    def __init__(self, r, home, generics):
        self.r, self.home, self.generics = r, home, generics
        self.near = {}
        uses = ['use std.map.Map', 'use tools.{noted, only_marked}']
        for m in ('near', 'far', 'deep.low', 'parcel', 'passing'):
            if m != home: uses.append(f'use {m}')
        taken = set(generics) | (set(SHAPES[home]) if home in SHAPES else set())
        for m in r.sample(sorted(SHAPES), 4):
            if m == home: continue
            for n in SHAPES[m]:
                if n not in taken and r.random() < .6:
                    taken.add(n)
                    self.near[n] = m
                    uses.append(f'use {r.choice(["passing", m]) if m in ("near",) and n in ("Pair", "Placed") else m}.{n}')
        if home in SHAPES: self.near.update({n: home for n in SHAPES[home]})
        self.uses = uses
    def gap(self): return self.r.choice(['', '', '', '', '', ' ', '\n        '])
    def row(self, depth, n):
        got = [self.any(depth - 1) for _ in range(n)]
        return (',' + self.r.choice([' ', '', ' ', '\n        '])).join(g[0] for g in got), [g[1] for g in got]
    def adt(self, m, n, count, text, counts, depth):
        if not count: return text, (m, n, [], counts)
        inner, args = self.row(depth, count)
        return f'{text}<{self.gap()}{inner}{self.gap()}>', (m, n, args, counts)
    def any(self, depth):
        r = self.r
        way = r.random()
        if depth <= 0 or way < .1:
            if self.generics and r.random() < .3:
                g = r.choice(self.generics)
                return g, (self.home, g, [], (0, 0))
            if r.random() < .6: return self.declared(0)
            t = r.choice(PLAIN)
            return t, (self.home, t, [], (0, 0))
        if way < .45:
            n = r.choice(['Vec', 'Vec', 'Box', 'Map'])
            m, count = STD[n]
            if n == 'Map':
                key = r.choice(['u32', 'u8', 'i64'])
                value = self.any(depth - 1)
                return f'Map<{key}, {value[0]}{self.gap()}>', (m, n, [(self.home, key, [], (0, 0)), value[1]], None)
            return self.adt(m, n, count, n, None, depth)
        if way < .65: return self.declared(depth)
        if way < .75:
            inner, args = self.row(depth, r.randint(2, 3))
            return f'({inner})', (self.home, None, args, (0, 0))
        if way < .83:
            inner, args = self.row(depth, 1)
            return f'[{inner}; {r.randint(1, 9)}]', (self.home, None, args, (0, 0))
        if way < .91:
            t, inner = self.any(depth - 1)
            if inner[1] == 'Option' or t.startswith('move fn'): return t, inner
            return f'{t}?', ('std.option', 'Option', [inner], (0, 2))
        if way < .97:
            inner, args = self.row(depth, r.randint(1, 3))
            if r.random() < .3: return f'move fn({inner})', (self.home, None, args + [(self.home, '()', [], (0, 0))], (0, 0))
            out = self.any(depth - 1)
            return f'move fn({inner}) -> {out[0]}', (self.home, None, args + [out[1]], (0, 0))
        return 'Box<any near.Shape>' if self.home != 'near' else 'Box<any Shape>', ('std.box', 'Box', [(self.home, 'any near.Shape' if self.home != 'near' else 'any Shape', [('near', 'Shape', [], (0, 0))], (0, 0))], None)
    def declared(self, depth):
        r = self.r
        short = [(m, n, n) for n, m in self.near.items()]
        full = [(m, n, f'{m.split(".")[-1]}.{n}') for m in SHAPES if m != self.home for n in SHAPES[m]] + ([('near', 'Placed', 'passing.Placed'), ('near', 'Pair', 'passing.Pair')] if self.home != 'passing' else [])
        fits = [(m, n, t) for m, n, t in (short if r.random() < .7 and short else full) if depth > 0 or not SHAPES[m][n][0]]
        if not fits: return 'u16', (self.home, 'u16', [], (0, 0))
        m, n, text = r.choice(fits)
        count, *counts = SHAPES[m][n]
        return self.adt(m, n, count, text, None if n == 'Orders' else tuple(counts), depth)

def shown(t):
    module, name, args, _ = t
    return f'{module}:{name}' + (f"<{''.join(shown(a) + ';' for a in args)}>" if args else '')

def agree(said, wanted):
    module, name, args, _ = wanted
    start = f'{module}:'
    if not said.startswith(start): return None
    rest = said[len(start):]
    if name is not None:
        if not rest.startswith(name): return None
        rest = rest[len(name):]
        return after(rest, args)
    for i in range(len(rest) + 1):
        if (not args or rest[i:i + 1] == '<') and (left := after(rest[i:], args)) is not None: return left
    return None
def after(rest, args):
    if not args: return rest
    if not rest.startswith('<'): return None
    rest = rest[1:]
    for a in args:
        rest = agree(rest, a)
        if rest is None or not rest.startswith(';'): return None
        rest = rest[1:]
    return rest[1:] if rest.startswith('>') else None

def program(seed, at):
    r = random.Random(seed)
    home = r.choice(['holder', 'holder', 'near', 'deep.low', 'far'])
    generics = r.choice([[], [], ['T'], ['T', 'Order'] if home == 'holder' else ['T']])
    types = Types(r, home, generics)
    fields = [(f'f{i}', *types.any(r.randint(1, 5))) for i in range(r.randint(2, 7))]
    for i, g in enumerate(generics): fields.append((f'g{i}', f'Vec<Vec<{g}>>', ('std.vec', 'Vec', [('std.vec', 'Vec', [(home, g, [], (0, 0))], None)], None)))
    def field(n, t, tree):
        ends = {'Vec': '[]', 'Option': 'None', 'Map': 'Map.new()'}.get(tree[1])
        return f'    pub {n}: {t}' + (f'{r.choice(["", " "])}= {ends}' if ends and t[-1] in '>?' and r.random() < .5 else '')
    given = f"<{', '.join(generics)}>" if generics else ''
    outer = f"@noted\n@only_marked\npub struct Outer{given} {{\n" + '\n'.join(field(*f) for f in fields) + '\n}\n'
    files = dict(DECLARED)
    files['passing'] = 'use near\npub use near.{Pair, Placed}\n'
    head = '\n'.join(types.uses) + '\n'
    files[home] = head + files.get(home, '') + outer
    call = r.choice(['main', 'main', 'other'])
    seen = ''.join(f'use {m}\n' for m in ('near', 'far', 'deep.low', 'parcel', 'passing', 'std.vec', 'std.box', 'std.map', 'std.option') + (('holder',) if home == 'holder' else ()))
    checks = f'use tools.{{again, marked_ones, told}}\n{seen}\nagain! {{ "{home}" "{given}" }}\npub fn said() -> str {{ told! {{ "{home}" }} }}\npub fn marked() -> str {{ marked_ones! {{ "{home}" }} }}\n'
    show = '\nfn main()\n    needs Out\n{\n    Out.println({0}said())\n    Out.println("==")\n    Out.println({0}marked())\n    Out.println("==")\n    Out.println({1}.as_attribute())\n}\n'
    if call == 'main': files['main'] = checks + show.replace('{0}', '').replace('{1}', home.split('.')[-1])
    else:
        files['other'] = checks
        files['main'] = f'use other\nuse {home}\n' + show.replace('{0}', 'other.').replace('{1}', home.split('.')[-1])
    shutil.rmtree(at, ignore_errors=True)
    for m, text in files.items():
        p = at / 'parcel/src/parcel.dream' if m == 'parcel' else at / 'app/src' / (m.replace('.', '/') + '.dream')
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text)
    (at / 'app/src/tools.dream').write_text(SHOWN)
    (at / 'parcel/dream.toml').write_text('[package]\nname = "parcel"\nversion = "1.0.0"\n')
    (at / 'app/dream.toml').write_text('[dependencies]\nparcel = { path = "../parcel" }\n')
    return fields

def one(seed):
    at = D / str(seed)
    fields = program(seed, at)
    p = subprocess.run([DREAM, 'run', '--accept-assume'], cwd=at / 'app', capture_output=True, text=True, timeout=300)
    if p.returncode: return seed, (p.stderr or p.stdout)[:1500]
    parts = p.stdout.split('\n==\n')
    if len(parts) != 3: return seed, p.stdout
    for how, part in zip(('items', 'marked', 'attribute'), parts):
        lines = [l for l in part.split('~') if l.strip()]
        tops = [l for l in lines if not l.startswith('  ')]
        if len(tops) != len(fields): return seed, f'{how}: {part}'
        for line, (name, _, tree) in zip(tops, fields):
            said, a, b = line.rsplit(' ', 2)
            if not said.startswith(name + ' ') or agree(said[len(name) + 1:], tree) != '' or tree[3] and (int(a), int(b)) != tree[3]:
                return seed, f'{how}: {line}\nwanted {name} {shown(tree)} {tree[3]}'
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
                if wrong <= int(os.environ.get('SHOW') or 5): print(f'seed {seed} ({D / str(seed)}):\n{said}\n')
    print(f'{count} programs, {wrong} wrong')
    sys.exit(wrong > 0)
