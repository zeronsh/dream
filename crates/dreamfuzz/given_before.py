import collections, concurrent.futures as cf, itertools, os, pathlib, re, subprocess, sys, tempfile
os.environ.setdefault('DREAM_VERIFY', '1')
ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get('DREAM', str(ROOT / 'target/fastrel/dream'))
OLD = os.environ.get('OLD')
D = pathlib.Path(tempfile.gettempdir()) / 'given_before'
HEAD = '''trait Shows { type View }
@derive(Clone)
struct Page { n: u8 }
struct Own<T> { t: T }
impl Shows for Page { type View = u16 }
impl<T> Shows for Own<T> { type View = T }
fn twice(n: u16) -> u16 { n * 2 }
fn wide(n: u32) -> u16 { 1 }
fn size(s: String) -> u16 { 3 }
fn said(n: u16) -> u16 needs Out { Out.println("said {n}"); n }
fn text(n: u8) -> String needs Out, Alloc { Out.println("text {n}"); "t{n}".to_string() }
fn page(n: u8) -> Page needs Out { Out.println("page {n}"); Page { n } }
fn own<T>(move t: T) -> Own<T> needs Out { Out.println("own"); Own { t: move t } }
'''
OF = {'page': ('page(1)', 'Page'), 'var': ('move p', 'Page'), 'text': ('own(text(2))', 'Own<String>'), 'own': ('own(move s)', 'Own<String>'), 'number': ('own(said(3))', 'Own<u16>'), 'literal': ('own(4)', 'Own<u16>')}
VALUES = {
    'C.View': ['said(5)', '6', '"lit"', 'text(7)', 'move s', 's', 's.clone()', 'true', '{ let k = said(8); k }', 'if q { 9 } else { said(10) }'],
    'C.View?': ['Some(said(5))', 'None', 'Some(6)', 'Some(text(7))', 'Some(move s)', '6'],
    'Vec<C.View>': ['[]', '[1, 2]', '[said(3)]', '[text(4)]', '[move s]'],
    '(u8, C.View)': ['(1, said(2))', '(1, 2)', '(1, text(3))', '(300, 1)'],
    'static fn(C.View) -> u16': ['twice', 'size', 'wide'],
    'move fn(C.View) -> u16': ['move |x| 5', 'move |x| x + 1', 'move |x| twice(x)', 'move |x| s.len as u16'],
}
SHAPES = {
    'fields': ('struct Kid<C: Shows> { a: %s, c: C, b: C.View? }', 'Kid@ { a: %s, c: %s, b: None }'),
    'fields turned': ('struct Kid<C: Shows> { c: C, b: C.View?, a: %s }', 'Kid@ { b: None, a: %s, c: %s }'),
    'fields of a case': ('enum Kid<C: Shows> { On { a: %s, c: C }, Off }', 'Kid@.On { a: %s, c: %s }'),
    'tuple struct': ('struct Kid<C: Shows>(%s, C)', 'Kid@(%s, %s)'),
    'case': ('enum Kid<C: Shows> { On(%s, C), Off }', 'Kid@.On(%s, %s)'),
    'call': ('struct Kid<C: Shows> { c: C }\nfn kid<C: Shows>(move a: %s, move c: C) -> Kid<C> { Kid { c: move c } }', 'kid@(%s, %s)'),
    'method': ('struct Kid<C: Shows> { c: C }\nstruct M { n: u8 }\nimpl M { fn kid<C: Shows>(self, move a: %s, move c: C) -> Kid<C> { Kid { c: move c } } }', 'm.kid@(%s, %s)'),
    'static': ('struct Kid<C: Shows> { c: C }\nimpl<C: Shows> Kid<C> { fn make(move a: %s, move c: C) -> Kid<C> { Kid { c: move c } } }', 'Kid@.make(%s, %s)'),
}
WAYS = {'open': '    let k = %s', 'typed': '    let k: Kid<%s> = %s'}


def program(shape, t, value, of, way):
    decl, made = SHAPES[shape]
    given, name = OF[of]
    call = made % (value, given)
    args = f'<{name}>' if way == 'written' else ''
    call = call.replace('@', args)
    line = WAYS['typed'] % (name, call) if way == 'typed' else WAYS['open'] % call
    m = '    let m = M { n: 1 }\n' if shape == 'method' else ''
    return HEAD + decl % t + f'\nfn is_kid<C: Shows>(k: Kid<C>) -> bool {{ true }}\nfn p0() -> Page {{ Page {{ n: 3 }} }}\nfn main() needs Out, Alloc {{\n    let q = p0().n == 4\n    let p = Page {{ n: 9 }}\n    let s = "s{{p.n}}".to_string()\n{m}{line}\n    Out.println("{{is_kid(k)}}")\n}}\n'


def run(binary, path):
    r = subprocess.run([binary, 'run', str(path)], capture_output=True, text=True, timeout=60, cwd=D)
    said = r.stdout + r.stderr
    codes = tuple(sorted(set(re.findall(r'error (E\d+)', said))))
    if not codes and r.returncode:
        return 'CRASH ' + said[-200:]
    return codes or r.stdout


def case(x):
    i, (shape, t, value, of) = x
    out = {}
    for way in ('written', 'open', 'typed'):
        f = D / f'{i}_{way}.dream'
        f.write_text(program(shape, t, value, of, way))
        out[way] = run(DREAM, f)
        if OLD:
            out['old ' + way] = run(OLD, f)
    return i, (shape, t, value, of), out


if __name__ == '__main__':
    jobs = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    step = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    D.mkdir(exist_ok=True)
    cases = [(s, t, v, o) for s in SHAPES for t in VALUES for v in VALUES[t] for o in OF]
    seen, shown = collections.Counter(), {}
    with cf.ThreadPoolExecutor(jobs) as ex:
        for i, c, out in ex.map(case, list(enumerate(cases))[::step]):
            for way in ('open', 'typed'):
                a, b = out['written'], out[way]
                kind = 'both print the same' if a == b and isinstance(a, str) else 'both refused' if isinstance(a, tuple) and isinstance(b, tuple) else f'REFUSED {way} {b}' if isinstance(b, tuple) else f'ACCEPTED {way}, written {a}' if isinstance(a, tuple) else f'OTHER OUTPUT {way}'
                seen[kind] += 1
                shown.setdefault(kind, []).append((i, *c))
            for way in ('written', 'open', 'typed') if OLD else ():
                a, b = out['old ' + way], out[way]
                kind = f'old {way}: ' + ('the same' if a == b else 'only now' if isinstance(a, tuple) and isinstance(b, str) else 'LOST' if isinstance(b, tuple) and isinstance(a, str) else 'other words' if isinstance(a, tuple) else 'OTHER OUTPUT')
                seen[kind] += 1
                shown.setdefault(kind, []).append((i, *c))
    for k, n in sorted(seen.items()):
        print(n, k, *(shown[k][:: max(1, len(shown[k]) // 3)][:3] if k.isupper() or any(w in k for w in ('REFUSED', 'ACCEPTED', 'OTHER', 'LOST')) else ()))
