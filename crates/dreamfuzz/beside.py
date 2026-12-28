import collections, concurrent.futures as cf, itertools, os, pathlib, re, subprocess, sys, tempfile
os.environ.setdefault('DREAM_VERIFY', '1')
ROOT = pathlib.Path(__file__).resolve().parents[2]
NEW = os.environ.get('DREAM', str(ROOT / 'target/release/dream'))
D = pathlib.Path(tempfile.gettempdir()) / 'beside'
CASES = 40
HEAD = '''use std.alloc.{Arena, Heap}
use std.lock.{Lock, Once}
use std.refs.{Cells, Ref}
use std.room.Room
use std.task.Channel
struct Count { n: u64 }
struct Beside<A, B> { a: A, b: B }
struct Stop { at: Lock<usize> }
struct Pipe { at: Channel<usize> }
struct Cell { at: Ref<usize> }
service Names { fn first() -> str from self }
struct Known { name: str }
impl Names for Known { fn first(self) -> str { self.name } }
service Lender { fn second() -> str from self; fn queue() -> view Channel<u64> from self; fn cell() -> Ref<u64> from self }
'''
HELD = [
    ('Lock<Vec<u64>>', 'Lock.new([0u64])', '{}.change(|mut all| {{ if all.len > 0 {{ all[0] = 0 }} }})', 'shared'),
    ('Lock<Vec<u64>>', 'Lock.new([0u64])', '{}.change(|mut all| all.push(1))', 'shared'),
    ('Lock<u64>', 'Lock.new(0u64)', '{}.change(|mut n| {{ n += 1 }})', 'shared'),
    ('Lock<Map<String, u64>>', 'Lock.new(Map.new())', '{}.change(|mut all| {{ all.insert("a".to_string(), 1) }})', 'shared'),
    ('Lock<String>', 'Lock.new("a".to_string())', '{}.change(|mut s| {{ s = "b".to_string() }})', 'shared'),
    ('Once<u64>', 'Once.new()', '{}.get(|| 5)', 'shared'),
    ('Channel<u64>', 'Channel.new(4)', '{}.close()', 'Io'),
    ('Channel<String>', 'Channel.new(4)', '{}.send("a".to_string()) else {{}}', 'Io'),
    ('Channel<u64>', 'Channel.new(4)', '{}.send(1) else {{}}', 'Io'),
    ('Ref<u64>', 'Ref.new(0u64)', '{}.set(5)', ''),
    ('Ref<Count>', 'Ref.new(Count {{ n: 1 }})', '{}.n = 5', ''),
    ('Ref<Ref<u64>>', 'Ref.new(Ref.new(0u64))', '{}.set(Ref.new(1u64))', 'Alloc'),
    ('Ref<Ref<u64>?>', 'Ref.new(None)', '{}.set(Some(Ref.new(1u64)))', 'Alloc'),
    ('Cells<u64>', 'Cells.new(2, 0u64)', '{}.at(0).set(5)', ''),
]
KEPT = [
    ('Ref<str>', 'Ref.new("a")', '{}.set({})', ''),
    ('Ref<Ref<str>>', 'Ref.new(Ref.new("a"))', '{}.set(Ref.new({}))', 'Alloc'),
    ('Cells<str>', 'Cells.new(2, "a")', '{}.at(0).set({})', ''),
]
SHAPES = {
    'struct': ('struct {P}S {{ name: str, all: {H} }}', '{P}S', '{P}S {{ name: {N}, all: {M} }}', 's.all', 's.name', ''),
    'turned': ('struct {P}S {{ all: {H}, name: str }}', '{P}S', '{P}S {{ all: {M}, name: {N} }}', 's.all', 's.name', ''),
    'generic': ('', 'Beside<str, {H}>', 'Beside {{ a: {N}, b: {M} }}', 's.b', 's.a', ''),
    'tuple': ('', '(str, {H})', '({N}, {M})', 's.1', 's.0', ''),
    'option': ('struct {P}S {{ name: str?, all: {H}? }}', '{P}S', '{P}S {{ name: Some({N}), all: Some({M}) }}', 'all', 'name', 'let Some(all) = s.all else {{ return }}; let Some(name) = s.name else {{ return }}; '),
    'whole': ('struct {P}S {{ name: str, all: {H} }}', '{P}S?', 'Some({P}S {{ name: {N}, all: {M} }})', 't.all', 't.name', 'let Some(t) = s else {{ return }}; '),
    'within': ('struct {P}T {{ all: {H} }}\nstruct {P}S {{ name: str, t: {P}T }}', '{P}S', '{P}S {{ name: {N}, t: {P}T {{ all: {M} }} }}', 's.t.all', 's.name', ''),
    'list': ('struct {P}S {{ names: [str], all: {H} }}', '{P}S', '{P}S {{ names: {L}, all: {M} }}', 's.all', 's.names[0]', ''),
}
NAMES = {
    'literal': ('"a name"', ''),
    'copied': ('own[..]', 'let own = "a name".to_string(); '),
    'env': ('found', 'let found = Env.get("NAME") else { "" }; '),
    'service': ('found', 'let found = Names.first(); '),
    'lender': ('found', 'let found = Lender.second(); '),
    'param': ('given', ''),
}
MADE = ['here', 'start', 'said', 'method', 'outer', 'handed']
WORK = ['plain', 'Alloc', 'shared Alloc', 'move', 'method', 'twice']
ASIDE = {
    'text': ('str', 'way'), 'texts': ('[str]', 'way[0]'), 'struct': ('Known', 'way.name'), 'structs': ('[Known]', 'way[0].name'),
    'map': ('Map<u64, str>', '(way.get(1) else { "" })'), 'list': ('Vec<str>', 'way[0]'), 'lists': ('Vec<[str]>', 'way[0][0]'),
    'maybe': ('str?', '(way else { "" })'), 'pair': ('(str, usize)', 'way.0'), 'box': ('Box<Known>', 'way.name'), 'owned': ('String', 'way[..]'),
    'owners': ('Vec<String>', 'way[0][..]'), 'cell': ('Ref<str>', 'way.get()'), 'lent': ('view Known', 'way.name'), 'numbers': ('[usize]', ''), 'number': ('usize', ''),
}
FIELDS = ['(view Stop)?', 'Stop?', '[Stop]?', '(view Pipe)?', 'Lock<usize>?', 'Lock<String>?', '(view Cell)?', 'Ref<usize>?', 'usize?']
ERRORS = {
    'owner': ('struct {}Bad {{ text: String }}', '{}Bad {{ text: "a".to_string() }}'), 'number': ('struct {}Bad {{ n: usize }}', '{}Bad {{ n: 1 }}'),
    'enum': ('enum {}Bad {{ text(String), none }}', '{}Bad.text("a".to_string())'), 'list': ('struct {}Bad {{ all: Vec<String> }}', '{}Bad {{ all: ["a".to_string()] }}'),
    'view': ('struct {}Bad {{ text: str }}', '{}Bad {{ text: "a" }}'),
}
WAYS = ['closed', 'looked at', 'both', 'closed in a branch', 'used before']


def cases():
    out = []
    for held, shape, name, made, work, right in itertools.chain(((*x, True) for x in itertools.product(HELD, SHAPES, NAMES, MADE, WORK)), ((*x, False) for x in itertools.product(KEPT, SHAPES, [n for n in NAMES if n != 'literal'], ['outer', 'handed'], WORK))):
        out.append((held, shape, name, made, work, right))
    for x in itertools.product(ASIDE, FIELDS, ERRORS, ['', ' from Alloc'], WAYS):
        out.append(('error', *x, True))
        if x[2] == 'view' and x[3] and ASIDE[x[0]][1]:
            out.append(('error', *x, False))
    return out


def beside_an_error(k, c):
    _, aside, field, error, says, way, right = c
    P, (t, seen), (declared, failed) = f'C{k}', ASIDE[aside], ERRORS[error]
    fails = f' needs Alloc fails {P}Bad{says}'
    fail = f'fail {failed.format(P)}'
    out = [declared.format(P), f'struct {P}Held {{ host: u32, s: {field} = None }}', f'impl {P}Held {{']
    out += [f'    fn new(move host: u32) -> {P}Held{fails} {{ if host == 0 {{ {fail} }}; {P}Held {{ host: move host }} }}']
    out += [f'    fn close(move self){fails} {{ {fail} }}', f'    fn look(self) -> usize{fails} {{ if self.host > 2 {{ {fail} }}; 1 }}', '}']
    work = {'closed': 'held.close()?', 'looked at': 'held.look()?', 'both': 'if held.look()? > 0 { held.close()? }', 'closed in a branch': 'if held.host > 1 { held.close()?; return }', 'used before': 'c0_use(way.LEN); held.close()?'}[way]
    work = work.replace('c0_use(way.LEN); ', f'let n = {seen}.len; if n > 3 {{ return }}; ' if seen else 'if way == way { return }; ' if t == 'usize' else 'if way.len > 3 { return }; ')
    if not right:
        work = f'if held.host > 1 {{ fail {P}Bad {{ text: {seen} }} }}; {work}'
    out += [f'fn c{k}_case(way: {t}){fails} {{ let held = {P}Held.new(1u32)?; {work} }}']
    return '\n'.join(out), ('error', aside, field, error, way), right


def write(k, c):
    if c[0] == 'error':
        return beside_an_error(k, c)
    held, shape, name, made, work, right = c
    H, M, act, need = held
    decl, ty, value, part, beside, before = SHAPES[shape]
    P = f'C{k}'
    p = f'c{k}_'
    text, first = NAMES[name]
    fill = lambda s, **x: s.format(P=P, H=H, M=M.replace('{{', '{').replace('}}', '}'), **x)
    T = fill(ty)
    out = [fill(decl)] if decl else []
    list_of = '&[NAME]'
    act = act.format(part) if right else act.format(part, beside)
    needs = {'plain': [], 'move': [], 'method': ['Alloc'], 'twice': ['Alloc'], 'Alloc': ['Alloc'], 'shared Alloc': ['shared Alloc']}[work]
    if need and need not in ('Io',) and not any(n.endswith('Alloc') for n in needs):
        needs = [{'shared': 'shared Alloc', 'Alloc': 'Alloc'}[need]]
    if need == 'shared':
        needs = ['shared Alloc' if n == 'Alloc' else n for n in needs]
    if need == 'Io':
        needs = [*needs, 'Io'] if any(n.endswith('Alloc') for n in needs) or 'send' not in act else ['Alloc', 'Io', *needs]
    said = ' needs ' + ', '.join(needs) if needs else ''
    body = f'{before.format()}{act}'
    if work == 'method' and T.startswith(P) and not T.endswith('?'):
        out.append(f'impl {P}S {{ fn work(self){said} {{ {body.replace("s.", "self.")} }} }}')
        call = 's.work()'
    elif work == 'move':
        out.append(f'fn {p}work(move s: {T}){said} {{ {body} }}')
        call = f'{p}work(move s)'
    else:
        out.append(f'fn {p}work(s: {T}){said} {{ {body} }}')
        call = f'{p}work(s)'
        if work == 'twice':
            out.append(f'fn {p}more(s: {T}){said} {{ {p}work(s) }}')
            call = f'{p}more(s)'
    listed = shape == 'list'
    N = 'names' if listed else 'name'
    given = ('names: [str]' if listed else 'name: str')
    build = value.replace('{N}', 'name').replace('{L}', 'names')
    build = fill(build)
    if made in ('outer', 'handed'):
        build = fill(value.replace('{N}', 'name').replace('{L}', 'names').replace('{M}', 'move all'))
        make = f'let s: {T} = {build}'
        if made == 'handed':
            out.append(f'fn {p}start({given}, move all: {H}) -> {T} {{ {build} }}')
            make = f'let s = {p}start({N}, move all)'
    elif made in ('start', 'method', 'said'):
        told = f' from ({N}, Alloc)' if made == 'said' else ''
        io = ', Io' if need == 'Io' else ''
        if made == 'method' and T == f'{P}S':
            out.append(f'impl {P}S {{ fn start({given}) -> {P}S needs Alloc{io} {{ {build} }} }}')
            make = f'let s = {P}S.start({N})'
        else:
            out.append(f'fn {p}start({given}) -> {T}{told} needs Alloc{io} {{ {build} }}')
            make = f'let s = {p}start({N})'
    else:
        make = f'let s: {T} = {build}'
    names = f'let name = {text}; ' + ('let names = [name]; ' if listed else '')
    if listed:
        make = re.sub(r'start\(names\b', 'start(names[..]', make).replace('names: names', 'names: names[..]')
    lender = ', Lender' if name == 'lender' else ''
    outer = f', move all: {H}' if made in ('outer', 'handed') else ''
    out.append(f'fn {p}case(given: str{outer}) needs shared Alloc, Env, Io, Names{lender} {{ {first}{names}{make}; {call} }}')
    return '\n'.join(out), (H, shape, name, made, work), right


def program(all_, which):
    out, at, line = [HEAD], [], HEAD.count('\n')
    for k in which:
        s = write(k, all_[k])[0] + '\n'
        at.append((line + 1, line + s.count('\n'), k))
        out.append(s)
        line += s.count('\n')
    out.append('fn main() {}\n')
    return ''.join(out), at


def judge(job):
    all_, which = job
    path = D / f'{which[0]}.dream'
    why, left = {}, list(which)
    while left:
        s, at = program(all_, left)
        path.write_text(s)
        x = subprocess.run([NEW, 'check', '--no-cache', '-j1', str(path)], capture_output=True, text=True, timeout=120)
        said = x.stdout + x.stderr
        bad = {}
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
        print(s)
        print(subprocess.run([NEW, 'check', str(path)], capture_output=True, text=True).stderr)
        return
    jobs = int(sys.argv[1]) if len(sys.argv) > 1 else os.cpu_count()
    step = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    picked = list(range(0, len(all_), step))
    parts = [(all_, picked[i:i + CASES]) for i in range(0, len(picked), CASES)]
    with cf.ThreadPoolExecutor(jobs) as pool:
        why = {k: w for part in pool.map(judge, parts) for k, w in part.items()}
    how, kinds, seen = collections.Counter(), collections.Counter(), {}
    for k in picked:
        _, tag, right = write(k, all_[k])
        w = why.get(k)
        kind = 'accepted' if w is None else 'refused' if w[0].startswith('E05') else 'no program'
        how['right ' * right + 'wrong ' * (not right) + kind] += 1
        if right and w:
            key = (kind, w[0], re.sub('`[^`]*`', '`..`', w[1])[:100])
            kinds[key] += 1
            seen.setdefault(key, []).append(k)
        elif not right and kind == 'no program':
            key = ('neighbour', kind, w[0], w[1][:100])
            kinds[key] += 1
            seen.setdefault(key, []).append(k)
        elif not right and w is None:
            key = ('WRONG', tag[0], tag[1], tag[2], tag[3])
            kinds[key] += 1
            seen.setdefault(key, []).append(k)
    print(dict(how))
    for key, n in kinds.most_common(40):
        print(n, *key, seen[key][:3])
    unsure = lambda k: all_[k][2] == 'lender'
    sys.exit(any((all_[k][5] and not unsure(k)) if k in why else not all_[k][5] for k in picked))


if __name__ == '__main__':
    main()
