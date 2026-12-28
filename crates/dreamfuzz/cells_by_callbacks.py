import collections, concurrent.futures as cf, itertools, os, pathlib, re, subprocess, sys, tempfile
os.environ.setdefault('DREAM_VERIFY', '1')
ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get('DREAM', str(ROOT / 'target/fastrel/dream'))
D = pathlib.Path(tempfile.gettempdir()) / 'cells_by_callbacks'
CALLS = {
    'one': ('b: X', 'c: C from (f, b)', 'f(c, b)', 'b'),
    'other': ('b: X', 'c: C from (f, b, d)', 'f(c, d)', 'd'),
    'changed': ('b: X', 'c: C from (f, b, d)', 'var k = b; k = d; f(c, k)', 'd'),
    'twice': ('b: X', 'c: C from (f, b, d)', 'f(c, d); f(c, b)', 'b'),
    'too little': ('b: X', 'c: C from (f, b)', 'f(c, d)', None),
    'without f': ('b: X', 'c: C from b', 'f(c, b)', None),
    'two': ('b: X, e: X', 'c: C from (f, b, d)', 'f(c, b, d)', 'b'),
    'handed on': ('b: X', 'c: C from (f, b)', 'inner(f, c, b, d)', 'b'),
    'never': ('b: X', 'c: C', 'let l = 1', ''),
}
CLOSURES = {'given': 'a.set(b)', 'short': 'a.set(short)', 'long': 'a.set(long)', 'part': 'a.set(cut(b))', 'chosen': 'a.set(if b.len > 900 { short } else { b })', 'kept': 'kept = b', 'before': 'a.set(kept); kept = b', 'inner': 'let g = || a.set(b); g()', 'text of its own': 'let s = "x{b}".to_string(); a.set(s)', 'other': 'a.set(e)'}
CELLS = {'Ref': ('Ref<X>', 'Ref.new("")', 'a.set(', 'c.get()'), 'Cells': ('Cells<X>', 'Cells.new(2, "")', 'a.at(1).set(', 'c.at(1).get()')}


def program(call, closure, cell, is_generic, b, d):
    params, into, body, _ = CALLS[call]
    of, new, put, read = CELLS[cell]
    text = 'T' if is_generic else 'str'
    fill = lambda s: re.sub(r'\bC\b', of, s).replace('X', text)
    head = lambda name, body: fill(f'fn {name}{"<T: Copy>" if is_generic else ""}(f: fn(a: C from b, {params}), {into}, b: X, d: X) {{ {body} }}')
    given = CLOSURES[closure].replace('a.set(', put)
    args = '|a, b, e|' if call == 'two' else '|a, b|'
    return f'''use std.alloc.Heap
use std.refs.{{Cells, Ref}}
fn made(t: str, n: u64) -> String needs Alloc {{ "<{{t}} {{n}}>" }}
fn cut(t: str) -> str from t {{ t[1..] }}
{head('inner', 'f(c, b, d)' if call == 'two' else 'f(c, b)')}
{head('call', body)}
fn go(long: str, later: str) needs Out, Alloc {{
    let c = {new}
    var kept = ""
    {{
        let own = made("short", 1)
        let short = own[..]
        call({args} {{ {given} }}, c, {b}, {d})
    }}
    let z = [made("zzzzz", 2), made("zzzzz", 3)]
    Out.println("[{{{read}}}] {{z.len}}")
}}
fn main() needs Out {{ provide Alloc = Heap {{}}; let w = made("long", 1); let v = made("long", 1); go(w, v) }}
'''


def stays(call, closure, b, d):
    last = CALLS[call][3]
    if last is None:
        return 'WRONG'
    texts = {'b': b, 'd': d}
    if last == '' or closure == 'kept':
        return ''
    if closure == 'before':
        return '' if call != 'twice' else texts['d']
    if closure in ('short', 'long'):
        return closure
    return {'text of its own': 'WRONG', 'other': d}.get(closure, texts[last])


def case(x):
    k, (call, closure, cell, is_generic, b, d) = x
    f = D / f'{k}.dream'
    f.write_text(program(call, closure, cell, is_generic, b, d))
    runs = [subprocess.run([DREAM, 'run', *how, str(f)], capture_output=True, text=True, timeout=60) for how in ([], ['-O'])]
    codes = re.findall(r'error (E\d+)', runs[0].stderr)
    held = stays(call, closure, b, d)
    is_wrong = held in ('WRONG', 'short')
    if codes:
        what = 'refused' if any(c.startswith('E05') for c in codes) else 'no program'
        return ('wrong ' if is_wrong else 'right ') + what, x, codes[0]
    if is_wrong:
        return 'WRONG ACCEPTED', x, runs[0].stdout.strip()
    text = '' if held == '' else 'long 1>' if closure == 'part' else '<long 1>'
    wanted = f'[{text}] 2\n'
    return 'right ran' if all(r.returncode == 0 and r.stdout == wanted for r in runs) else 'RIGHT RAN WRONG', x, runs[0].stdout.strip()


def main():
    D.mkdir(exist_ok=True)
    keys = [x for x in itertools.product(CALLS, CLOSURES, CELLS, (True, False), ('long', 'short'), ('later', 'short')) if x[1] != 'other' or x[0] == 'two']
    found, shown = collections.Counter(), collections.defaultdict(list)
    with cf.ThreadPoolExecutor(int(os.environ.get('JOBS') or 5)) as pool:
        for what, x, why in pool.map(case, enumerate(keys)):
            found[what] += 1
            shown[what].append((x, why))
    print(dict(found))
    for what, l in shown.items():
        if what not in ('right ran', 'wrong refused'):
            print(what, *[dict(collections.Counter(x[0][1][i] for x in l)) for i in range(6)], [(D / f'{x[0][0]}.dream').name + ' ' + x[1] for x in l[:4]])
    return any(k in ('WRONG ACCEPTED', 'RIGHT RAN WRONG') for k in found)


if __name__ == '__main__':
    sys.exit(main())
