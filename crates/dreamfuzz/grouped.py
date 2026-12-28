import collections, concurrent.futures as cf, itertools, os, pathlib, re, subprocess, sys, tempfile
os.environ.setdefault('DREAM_VERIFY', '1')
ROOT = pathlib.Path(__file__).resolve().parents[2]
NEW = os.environ.get('DREAM', str(ROOT / 'target/release/dream'))
D = pathlib.Path(tempfile.gettempdir()) / 'grouped'
CASES = 60
HEAD = '''use std.refs.Ref
use std.task.Channel
struct Node { name: str, n: usize }
struct Inner { t: str, n: usize }
fn same<A>(a: A) -> A from a { a }
fn copied<A: Copy>(a: A) -> A from a { a }
'''
CELLS = {
    'ref': ('Ref<str>', 'Ref<str>', 'Ref.new({t})', '{c}.set({t})', ''),
    'opt': ('Ref<Option<str>>', 'Ref<Option<str>>', 'Ref.new(Some({t}))', '{c}.set(Some({t}))', ''),
    'node': ('Ref<Node>', 'Ref<Node>', 'Ref.new(Node {{ name: {t}, n: 1 }})', '{c}.name = {t}', ''),
    'cells': ('Ref<Ref<str>>', 'Ref<Ref<str>>', 'Ref.new(Ref.new({t}))', '{c}.set(Ref.new({t}))', 'Alloc'),
    'channel': ('Channel<str>', 'view Channel<str>', 'Channel.new(4)', '{c}.send({t}) else {{ }}', 'Io'),
}
SHAPES = {
    'tuple': ('', '(G, str)', '({c}, {t})', '{n}.0', '{n}.1', '{n}.0', '(c, t)'),
    'back': ('', '(str, G)', '({t}, {c})', '{n}.1', '{n}.0', '{n}.1', '(t, c)'),
    'struct': ('struct S {{ c: G, t: str }}', 'S', 'S {{ c: {c}, t: {t} }}', '{n}.c', '{n}.t', '{n}.c', 'S {{ c, t }}'),
    'nested': ('struct S {{ of: (G, usize), t: str }}', 'S', 'S {{ of: ({c}, 1), t: {t} }}', '{n}.of.0', '{n}.t', '{n}.of.0', 'S {{ of: (c, _), t }}'),
    'inner': ('struct S {{ c: G, i: Inner }}', 'S', 'S {{ c: {c}, i: Inner {{ t: {t}, n: 1 }} }}', '{n}.c', '{n}.i.t', '{n}.c', 'S {{ c, i: Inner {{ t, .. }} }}'),
    'list': ('struct S {{ c: G, all: [str] }}', 'S', 'S {{ c: {c}, all: [{t}] }}', '{n}.c', '{n}.all[0]', '{n}.c', None),
    'slice': ('struct S {{ all: [G], t: str }}', 'S', 'S {{ all: [{c}, {c}], t: {t} }}', '{n}.all[0]', '{n}.t', '{n}.all[1]', None),
    'twice': ('struct S {{ c: G, t: str, d: G }}', 'S', 'S {{ c: {c}, t: {t}, d: {c} }}', '{n}.c', '{n}.t', '{n}.d', None),
    'maybe': ('struct S {{ c: G, t: str? }}', 'S', 'S {{ c: {c}, t: Some({t}) }}', '{n}.c', '({n}.t else {{ "" }})', '{n}.c', None),
    'enum': ('enum S {{ Empty, Both(G, str) }}', 'S', 'S.Both({c}, {t})', None, None, None, 'Both(c, t)'),
}
STORES = {
    'direct': 'let n = {make}\n    {store}',
    'given': 'let n = {make}\n    {store_b}',
    'fn': 'let n = {make}\n    put{k}(n)',
    'method': 'let n = {make}\n    n.put{k}()',
    'apart': 'let n = {make}\n    lay{k}({cell}, {text})',
    'taken': 'let n = {make}\n    let c = {cell}\n    {store_taken}',
    'let': 'let n = {make}\n    let {pattern} = n{otherwise}\n    {store_ct}',
    'if': 'let n = {make}\n    if n is {pattern} {{ {store_ct} }}',
    'match': 'let n = {make}\n    match n {{\n        {pattern} => {{ {store_ct} }}\n        _ => {{ }}\n    }}',
    'pair': 'let n = pair{k}(v, b)\n    if n is {pattern} {{ {store_ct} }}',
    'pair, fn': 'let n = pair{k}(v, b)\n    put{k}(n)',
    'generic': 'let n = same({make})\n    if n is {pattern} {{ {store_ct} }}',
    'closure': 'let n = {make}\n    let f = || {{ {store} }}\n    f()',
    'handed': 'let n = {make}\n    let f = |c: {G}, t: str| {{ {store_ct} }}\n    f(v, b)',
    'copy': 'let n = {make}\n    let m = n\n    {store_m}',
    'loop': 'let n = {make}\n    for i in 0..2 {{ {store} }}',
    'branch': 'let n = {make}\n    if a.len > 3 {{ {store} }}',
    'items': 'let n = {make}\n    let l = [n]\n    for m in l {{ {store_m} }}',
    'list': 'let n = {make}\n    var l: Vec<{T}> = []\n    l.push({make})\n    let m = l[0]\n    {store_m}',
    'option': 'let n = {make}\n    let o = Some({make})\n    if o is Some(m) {{ {store_m} }}',
    'late text': 'var n = {make_empty}\n    {put_text}\n    {store}',
    'late cell': 'var n = {make_other}\n    {put_cell}\n    {store}',
    'either': 'let n = if a.len > 3 {{ {make} }} else {{ {make_other} }}\n    {store}',
    'later': 'var n = {make_other}\n    if a.len > 3 {{ n = {make} }}\n    {store}',
    'at the end': 'let n = {make}\n    defer {store}',
}
RESULTS = {
    'cell': ('', 'v'),
    'part': ('', '{part}'),
    'before': ('let r = {part}\n    ', 'r'),
    'after': ('', '{{ let r = {part}\n    r }}'),
    'same': ('', 'copied({part})'),
    'closure': ('', '{{ let g = || {part}\n    g() }}'),
    'copy': ('', '{{ let k = n\n    {part_k} }}'),
    'in a cell': ('let into = Ref.new({part})\n    ', 'into.get()'),
    'in a list': ('let into = [{part}]\n    ', 'into[0]'),
}


def cases():
    out = []
    for cell, shape, store, result, kind in itertools.product(CELLS, SHAPES, STORES, RESULTS, ('wrong', 'right', 'calm')):
        _, _, _, cell_at, _, _, pattern = SHAPES[shape]
        text = STORES[store]
        if pattern is None and '{pattern}' in text or cell_at is None and (result != 'cell' or re.search(r'\{(store|store_b|store_m|store_taken|put_text|put_cell|cell)\}', text)):
            continue
        if store == 'method' and not SHAPES[shape][0] or store in ('fn', 'pair, fn', 'method') and cell_at is None:
            continue
        if store == 'late text' and shape in ('list', 'maybe') or store == 'late cell' and shape in ('slice', 'twice'):
            continue
        if cell == 'channel' and (result in ('before', 'after', 'same', 'closure', 'copy', 'in a cell', 'in a list') or result == 'part'):
            continue
        out.append((cell, shape, store, result, kind))
    return out


def write(k, case):
    cell, shape, store, result, kind = case
    C, G, new, put, service = CELLS[cell]
    decl, T, make, cell_at, text_at, part_at, pattern = SHAPES[shape]
    name = f'S{k}'
    named = lambda s: re.sub(r'\bG\b', G, re.sub(r'\bS\b', name, s))
    into = lambda c, t: put.format(c=c, t=t) if kind != 'calm' else f'same({t}.len)'
    at = lambda s, n: s.format(n=n) if s else ''
    of = lambda c, t: named(make.format(c=c, t=t))
    T = named(T)
    pattern = named(pattern.format()) if pattern else ''
    needs = f' needs {service}' if service and kind != 'calm' else ''
    parts = dict(
        k=k, G=G, T=T, pattern=pattern, otherwise=' else { return v }' if shape == 'enum' else '', make=of('v', 'b'), make_empty=of('v', '""'), make_other=of('other', 'b'),
        store=into(at(cell_at, 'n'), at(text_at, 'n')), store_b=into(at(cell_at, 'n'), 'b'), store_m=into(at(cell_at, 'm'), at(text_at, 'm')), store_ct=into('c', 't'),
        store_taken=into('c', at(text_at, 'n')), cell=at(cell_at, 'n'), text=at(text_at, 'n'), put_text=f'{at(text_at, "n")} = b', put_cell=f'{at(cell_at, "n")} = v',
    )
    body = STORES[store].format(**parts)
    first, last = RESULTS[result]
    of_result = dict(part=at(part_at, 'n'), part_k=at(part_at, 'k'))
    if first:
        head, rest = body.split('\n    ', 1)
        body = f'{head}\n    {first.format(**of_result)}{rest}'
    if '{make_other}' in STORES[store]:
        body = f'let other = {new.format(t="a")}\n    {body}'
    more = [named(decl.format())]
    f = ' from n' if kind != 'calm' else ''
    if store in ('fn', 'pair, fn'):
        more.append(f'fn put{k}(n: {T}{" from Alloc" if service == "Alloc" and f else f}){needs} {{ {parts["store"]} }}')
    if store == 'method':
        own = into(at(cell_at, 'self'), at(text_at, 'self'))
        more.append(f'impl {name} {{ fn put{k}(self{(" from Alloc" if service == "Alloc" else " from self") if f else ""}){needs} {{ {own} }} }}')
    if store == 'apart':
        more.append(f'fn lay{k}(c: {G}{(" from (t, Alloc)" if service == "Alloc" else " from t") if kind != "calm" else ""}, t: str){needs} {{ {parts["store_ct"]} }}')
    if store in ('pair', 'pair, fn'):
        more.append(f'fn pair{k}(c: {G}, t: str) -> {T} from (c, t) {{ {of("c", "t")} }}')
    given = '(a, b, Alloc)' if kind == 'right' else '(a, Alloc)'
    services = 'Alloc, Io' if service == 'Io' else 'Alloc'
    more.append(f'fn t{k}(a: str, b: str) -> {C} from {given}\n    needs {services}\n{{\n    let v = {new.format(t="a")}\n    {body}\n    {last.format(**of_result)}\n}}')
    return '\n'.join(m for m in more if m) + '\n'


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
    all_ = cases()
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
        cell, shape, store, result, kind = all_[k]
        w = why.get(k)
        came = 'accepted' if w is None else 'refused' if w[0].startswith('E05') else 'no program'
        how[f'{kind} {came}'] += 1
        if kind == 'wrong' and w is None:
            key = ('WRONG', cell, store, result)
        elif w is not None and (kind != 'wrong' or came == 'no program'):
            key = (kind, came, w[0], re.sub('`[^`]*`', '`..`', w[1])[:100])
        else:
            continue
        kinds[key] += 1
        seen.setdefault(key, []).append(k)
    print(dict(how))
    for key, n in kinds.most_common(40):
        print(n, *key, seen[key][:3])
    sys.exit(how['wrong accepted'] > 0)


if __name__ == '__main__':
    main()
