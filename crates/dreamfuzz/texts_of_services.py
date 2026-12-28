import collections, concurrent.futures as cf, itertools, os, pathlib, re, subprocess, tempfile
os.environ.setdefault('DREAM_VERIFY', '1')
ROOT = pathlib.Path(__file__).resolve().parents[2]
NEW = os.environ.get('DREAM', str(ROOT / 'target/fastrel/dream'))
OLD = os.environ.get('OLD')
LED = 'LED' in os.environ
D = pathlib.Path(tempfile.gettempdir()) / 'texts_of_services'
TEXTS = {
    'str': ('str', 'self.name', '{}'), 'list': ('[str]', 'self.names', '{}[0]'), 'maybe': ('str?', 'Some(self.name)', '({} else {{ "" }})'), 'pair': ('(str, u8)', '(self.name, 1)', '{}.0'),
    'record': ('view Known', 'self.known', '{}.t'), 'copied': ('V', 'V {{ at: self.name }}', '{}.at'),
}
CELLS = {
    'ref': ('Ref<Ref<u64>>', 'Ref.new(Ref.new(0u64))', '{}.set(Ref.new(7u64))', '{}.get().get()', '7'),
    'text': ('Ref<str>', 'Ref.new("")', '{}.set(made("t", 7))', '{}.get()', '<t 7>'),
    'its text': ('Ref<str>', 'Ref.new("")', '{}.set(NAME)', '{}.get()', 'a name'),
    'cells': ('Cells<str>', 'Cells.new(2, "")', '{}.at(0).set(made("t", 7))', '{}.at(0).get()', '<t 7>'),
    'its cells': ('Cells<str>', 'Cells.new(2, "")', '{}.at(0).set(NAME)', '{}.at(0).get()', 'a name'),
    'maybe': ('Ref<str?>', 'Ref.new(None)', '{}.set(Some(made("t", 7)))', '({}.get() else {{ "" }})', '<t 7>'),
    'channel': ('Channel<String>', 'Channel.new(4)', '{}.send(made("t", 7).to_string()) else {{}}', '({}.receive_now() else {{ "" }})', '<t 7>'),
    'channel of texts': ('Channel<str>', 'Channel.new(4)', '{}.send(NAME) else {{}}', '({}.receive_now() else {{ "" }})', 'a name'),
}
FROM = ['own', 'start', 'moved'] if LED else ['own', 'start', 'moved', 'lender', 'outside', 'given']
WORK = ['here', 'function', 'method', 'closure', 'handed on']


def program(text, cell, origin, work, inner):
    T, gives, seen = TEXTS[text]
    C, new, act, read, _ = CELLS[cell]
    seen = seen.replace('{{', '{').replace('}}', '}')
    name = lambda s: seen.replace('{}', f'{s}.name')
    do = lambda s: act.format(f'{s}.all').replace('NAME', name(s))
    is_channel = C.startswith('Channel')
    lent = 'view ' * is_channel + C
    given = '' if is_channel else f'fn beside(name: {T}, all: {C}) -> S {{ S {{ name, all }} }}\n'
    out = [f'''use std.alloc.{{Arena, Heap}}
use std.refs.{{Cells, Ref}}
use std.task.Channel
struct Known {{ t: String }}
struct V {{ at: str }}
service Lender {{ fn text() -> {T} from self; fn cell() -> {lent} from self }}
struct Holds {{ name: str, names: [str], known: view Known, cell: {lent} }}
impl Lender for Holds {{ fn text(self) -> {T} {{ {gives.replace('{{', '{').replace('}}', '}')} }}; fn cell(self) -> {lent} {{ self.cell }} }}
struct S {{ name: {T}, all: {C} }}
fn made(t: str, n: u64) -> str needs Alloc {{ "<{{t}} {{n}}>" }}
fn start(name: {T}) -> S needs Alloc, Io {{ S {{ name, all: {new} }} }}
fn join(name: {T}, move all: {C}) -> S {{ S {{ name, all: move all }} }}
{given}fn put(s: S) needs Alloc, Io {{ {do('s')} }}
fn put_on(s: S) needs Alloc, Io {{ put(s) }}
impl S {{ fn put(self) needs Alloc, Io {{ {do('self')} }} }}
fn show(t: str) needs Out {{ Out.println("[{{t}}]") }}
fn more() needs Alloc {{ let l = [made("zzzzz", 1), made("zzzzz", 2)]; let k = l.len }}''']
    made = {'own': f'S {{ name, all: {new} }}', 'start': 'start(name)', 'moved': f'join(name, {new})', 'lender': 'S { name, all: Lender.cell() }', 'outside': 'S { name, all: outer }', 'given': 'beside(name, outer)'}[origin]
    call = {'here': do('s'), 'function': 'put(s)', 'method': 's.put()', 'closure': f'let f = || {{ {do("s")} }}; f()', 'handed on': 'put_on(s)'}[work]
    after = {'lender': 'Lender.cell()', 'outside': 'outer', 'given': 'outer'}.get(origin, 's.all')
    look = lambda c: f'show({read.format(c).replace("{{", "{").replace("}}", "}")})' if C != 'Ref<Ref<u64>>' else f'show("{{{read.format(c)}}}")'
    body = f'let name = Lender.text()\n        let s = {made}\n        {call}'
    if LED:
        out.append(f'''fn inside(name: {T}) needs Alloc, Io, Out {{
    let s = {made}
    {call}
    {look('s.all')}
}}''')
        body, after = 'inside(Lender.text())', 'outer'
    if inner == 'inner':
        lines = f'''    let outer: {C} = {new}
    let base: {C} = {new}
    let own = made("a name", 0)[1..7].to_string()
    let known = Known {{ t: own.clone() }}
    let names = [own[..]]
    {{
    provide Lender = Holds {{ name: own, names, known, cell: base }}
        {{
        provide Alloc = Heap {{}}
        {body}
        {look('s.all') if after == 's.all' else ''}
        }}
        more()
        {look(after) if after == 'Lender.cell()' else ''}
    }}
    more()
    {look('outer') if after == 'outer' else ''}'''
    else:
        lines = f'''    let outer: {C} = {new}
    let base: {C} = {new}
    let own = made("a name", 0)[1..7].to_string()
    let known = Known {{ t: own.clone() }}
    let names = [own[..]]
    {{
    provide Lender = Holds {{ name: own, names, known, cell: base }}
        {body}
        {look(after) if after != 'outer' else ''}
    }}
    more()
    {look('outer') if after == 'outer' else ''}'''
    out.append(f'fn main() needs Alloc, Io, Out {{\n    provide Alloc = Heap {{}}\n{lines}\n}}\n')
    return '\n'.join(out)


def is_wrong(text, cell, origin, work, inner):
    of_lender = 'its' in cell or cell == 'channel of texts'
    if origin in ('outside', 'given'):
        return of_lender or inner == 'inner'
    if origin == 'lender':
        return inner == 'inner' and not of_lender
    return False


def run(dream, f):
    said = ''
    for how in (['run'], ['run', '-O']):
        r = subprocess.run([dream, *how, str(f)], capture_output=True, text=True, timeout=60)
        said = r.stdout + r.stderr
        code = re.search(r'error (E\d+): (.*)', said)
        if code:
            return 'refused', code[0]
        if r.returncode:
            return 'FAILS', said[-200:]
    return 'ran', said


def case(x):
    k, key = x
    f = D / f"c{k}_{os.environ.get('PART', '0')[0]}.dream"
    f.write_text(program(*key))
    return k, key, run(NEW, f), run(OLD, f) if OLD else ('', '')


if __name__ == '__main__':
    D.mkdir(exist_ok=True)
    part, parts = (int(x) for x in os.environ.get('PART', '0/1').split('/'))
    keys = list((x for x in itertools.product(TEXTS, CELLS, FROM, WORK, ['one', 'inner']) if 'channel' not in x[1] or x[2] in ('own', 'start', 'moved')))[part::parts]
    seen, shown = collections.Counter(), collections.defaultdict(list)
    with cf.ThreadPoolExecutor(int(os.environ.get('JOBS', '8'))) as ex:
        for k, key, new, old in ex.map(case, enumerate(keys)):
            wrong = is_wrong(*key)
            right_output = f'[{CELLS[key[1]][4]}]' in new[1]
            what = new[0] if new[0] != 'ran' or right_output else 'PRINTS ANOTHER'
            if new[0] == 'refused' and not re.search(r'E05', new[1]):
                what = 'no program'
            kind = f'{"wrong" if wrong else "right"} {what}' + (f', {old[0]} before' if old[0] and old[0] != new[0] else '')
            seen[kind] += 1
            shown[kind].append((k, key, new[1][:150]))
    print(dict(seen))
    for kind, all_ in shown.items():
        if kind not in ('right ran', 'wrong refused'):
            for i in range(5):
                print(kind, collections.Counter(x[1][i] for x in all_).most_common(8))
            for text, n in collections.Counter(re.sub('`[^`]*`', '..', x[2]) for x in all_).most_common(5):
                print('   ', n, text[:140], [x[0] for x in all_ if re.sub('`[^`]*`', '..', x[2]) == text][:3])
