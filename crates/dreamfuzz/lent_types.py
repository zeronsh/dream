import collections, concurrent.futures as cf, os, pathlib, re, subprocess, tempfile
os.environ.setdefault('DREAM_VERIFY', '1')
ROOT = pathlib.Path(__file__).resolve().parents[2]
NEW = os.environ.get('DREAM', str(ROOT / 'target/fastrel/dream'))
OLD = os.environ.get('OLD')
D = pathlib.Path(tempfile.gettempdir()) / 'lent_types'
HEAD = '''struct Cell<T> { value: T }
impl<T> Cell<T> { fn get(self) -> view T { self.value } }
@derive(Clone)
struct P { t: String, n: u64 }
trait Says { fn say(self) -> str from self }
impl Says for String { fn say(self) -> str from self { self } }
impl Says for P { fn say(self) -> str from self { self.t } }
trait Takes<T> { fn taken(x: T) -> Self needs Alloc }
impl<T: Clone + Owned> Takes<T> for Cell<T> { fn taken(x: T) -> Self needs Alloc { Cell { value: x.clone() } } }
trait Shape { type Of }
impl Shape for String { type Of = u8 }
impl Shape for P { type Of = String }
fn lent<T>(x: T) -> T { x }
fn borrowed<T>(x: view T) -> view T { x }
fn given<T, U: Takes<T>>(x: T) -> U needs Alloc { U.taken(x) }
fn given_two<T: Says, U: Takes<T>>(x: T, y: T) -> U needs Alloc { if x.say().len > y.say().len { U.taken(x) } else { U.taken(y) } }
fn given_with<T, U: Takes<T>, W>(x: T, w: W) -> (U, W) needs Alloc { (U.taken(x), w) }
fn given_call<T, U: Takes<T>>(x: T, f: fn(T) -> bool) -> U needs Alloc { if f(x) { U.taken(x) } else { U.taken(x) } }
fn owned<T: Owned + Clone>(x: T) -> T needs Alloc { x.clone() }
fn owned_say<T: Owned + Says>(x: T) -> str from x { x.say() }
fn say<T: Says>(x: T) -> str from x { x.say() }
fn both<T: Says>(x: T, y: T) -> T { if x.say().len > y.say().len { x } else { y } }
fn shape<T: Shape>(x: T, y: Option<T.Of>) -> bool { y is Some(_) }
fn many<T: Clone + Owned>(x: T) -> Vec<T> needs Alloc { [x.clone(), x.clone()] }
fn maybe<T>(x: T) -> Option<T> { Some(x) }
fn seen<T>(x: T) -> view T { x }
'''
KINDS = {'String': ('String', '"abc{n}"', 'X[..]'), 'P': ('P', 'P { t: "abc{n}", n }', 'X.t'), 'number': ('u64', 'n', 'X')}
ARGS = {
    'field': 'a.value', 'method': 'a.get()', 'local': 'k', 'if': 'if n > 1 { a.get() } else { b.get() }', 'if mixed': 'if n > 1 { a.get() } else { b.value }',
    'match': 'match n { 0 => a.get(), _ => b.get() }', 'block': '{ let z = b.get(); z }', 'item': 'l[0]', 'option': 'l.first() else { a.value }', 'call': 'lent(a.get())', 'borrowed': 'borrowed(a.value)',
    'nested': 'lent(lent(b.get()))', 'loop item': 'x', 'paren': '(a.get())',
}
USES = {
    'given': 'let r: Cell<TY> = given(ARG); let r = r.value', 'given late': 'let r = given(ARG); let q: Cell<TY> = move r; let r = q.value',
    'given two': 'let r: Cell<TY> = given_two(ARG, b.get()); let r = r.value', 'given two places': 'let r: Cell<TY> = given_two(b.value, ARG); let r = r.value',
    'given with': 'let (r, w) : (Cell<TY>, u8) = given_with(ARG, 7u8); let r = r.value', 'given call': 'let r: Cell<TY> = given_call(ARG, |x| true); let r = r.value',
    'owned': 'let r = owned(ARG)', 'owned typed': 'let r: TY = owned(ARG)', 'say': 'let r = say(ARG).to_string()', 'owned say': 'let r = owned_say(ARG).to_string()', 'both': 'let r = both(ARG, b.get())', 'both itself': 'let r = both(ARG, ARG)',
    'shape': 'let r = shape(ARG, None)', 'many': 'let v = many(ARG); let r = v[1]', 'maybe': 'let r = maybe(ARG) else { return }', 'seen': 'let r = seen(ARG)', 'lent': 'let r = lent(ARG)',
    'in a call': 'let r = lent(lent(ARG))', 'explicit': 'let r: Cell<TY> = given<TY, Cell<TY>>(ARG); let r = r.value',
}


def program(kind, arg, use):
    ty, made, shown = KINDS[kind]
    text = USES[use].replace('ARG', ARGS[arg]).replace('TY', ty)
    show = shown.replace('X', 'r')
    if use in ('say', 'owned say', 'shape'):
        show = 'r'
    if text.count('let r = r.value') and kind != 'number':
        text, show = text.replace('; let r = r.value', '').replace('; let r = q.value', '; let r = move q'), shown.replace('X', 'r.value')
    return f'''{HEAD}fn make(n: u64) -> {ty} needs Alloc {{ {made} }}
fn main() needs Alloc, Out {{
    let a = Cell {{ value: make(1) }}
    let b = Cell {{ value: make(22) }}
    let l = [make(3), make(4)]
    let k = a.get()
    let n = l.len
    for x in l {{
        {text}
        let more = [make(5), make(6)]
        Out.println("{{{show}}} {{more.len}}")
    }}
}}
'''


def run(dream, f):
    r = subprocess.run([dream, 'run', str(f)], capture_output=True, text=True, timeout=60)
    said = r.stdout + r.stderr
    code = re.search(r'error (E\d+): (.*)', said)
    if code:
        return 'refused', code[0]
    return ('ran', r.stdout) if r.returncode == 0 else ('FAILS', said[-300:])


def case(x):
    k, (key, text) = x
    f = D / f'c{k}.dream'
    f.write_text(text)
    return key, k, run(NEW, f), run(OLD, f) if OLD else None


if __name__ == '__main__':
    D.mkdir(exist_ok=True)
    all_ = [((k, a, u), program(k, a, u)) for k in KINDS for a in ARGS for u in USES if not (k == 'number' and u in ('given two', 'given two places', 'say', 'owned say', 'both', 'both itself', 'shape'))]
    seen, shown, by = collections.Counter(), collections.defaultdict(list), {}
    with cf.ThreadPoolExecutor(int(os.environ.get('JOBS', '8'))) as ex:
        for key, k, new, old in ex.map(case, enumerate(all_)):
            by.setdefault((key[0], key[2]), {})[key[1]] = new
            kind = new[0]
            if old and new != old:
                kind = f'{old[0]} before, {new[0]} now' if new[0] != old[0] else f'other {new[0]}'
            seen[kind] += 1
            shown[kind].append((k, *key, new[1][:140] if new[0] != 'ran' else ''))
    at_a = ('field', 'method', 'local', 'call', 'borrowed', 'paren', 'if mixed')
    for (kind, use), of in by.items():
        ran = {of[a][1] for a in at_a if of[a][0] == 'ran'}
        if len(ran) > 1 or any(v[0] == 'ran' and not re.search(r'^(abc)?\d|^true|^false', v[1]) for v in of.values()):
            print('PRINTS ANOTHER', kind, use, of)
    print(dict(seen))
    for kind, all_ in shown.items():
        if kind != 'ran':
            ways = collections.Counter((u, re.sub(r'`[^`]*`', '..', w)[:80]) for _, _, _, u, w in all_)
            for (u, w), n in ways.most_common(60):
                print(kind, n, u, '|', ', '.join(sorted({a for _, _, a, v, _ in all_ if v == u}))[:120], '|', w, '|', next(k for k, _, _, v, _ in all_ if v == u))
