import collections, itertools, os, pathlib, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
os.environ.setdefault('DREAM_VERIFY', '1')
ROOT = pathlib.Path(__file__).resolve().parents[2]
NEW = os.environ.get('DREAM', str(ROOT / 'target/release/dream'))
OLD = os.environ.get('OLD')
D = pathlib.Path(tempfile.mkdtemp(prefix='held_apart'))
HEAD = '''fn gives(n: usize) -> Iter<String> needs Alloc { for i in 0..n { yield "g{i}" } }
fn list(n: usize) -> Vec<usize> needs Alloc { [2; n] }
fn same<T>(move t: T) -> T { t }
fn eat(move it: Iter<String>) -> usize { var n = 0
 for x in it { n += x.len }
 n }
'''
MADE = {
    'for': 'for x in gives(N) { total += x.len }',
    'flat': 'for x in gives(N).flat_map(|n| gives(n.len)) { total += x.len }',
    'let': 'let itI = gives(N)\n for x in itI { total += x.len }',
    'count': 'total += gives(N).count()',
    'map': 'for x in gives(N).map(|s| s.len) { total += x }',
    'both': 'let itI = gives(N)\n for x in gives(2) { total += x.len }\n for x in itI { total += x.len }',
}
USED = {
    'for': 'for x in V { total += x.len }',
    'count': 'total += V.count()',
    'map': 'for x in V.map(|s| s.len) { total += x }',
    'flat': 'for x in V.flat_map(|n| gives(n.len)) { total += x.len }',
    'closure': 'let f = || V.count()\n total += f()',
    'same': 'let c = same(move V)\n for x in c { total += x.len }',
    'eat': 'total += eat(move V)',
    'if': 'let c = if total > 100 { gives(1) } else { V }\n for x in c { total += x.len }',
    'early': 'for x in V { total += x.len\n if total > 4 { break } }',
    'none': 'total += 0',
    'arg': 'for x in gives(V.count()) { total += x.len }',
    'more': 'let c = gives(1)\n for x in c { total += x.len }\n for y in V { total += y.len }',
}
BEFORE = {'none': '', 'text': 'let first = "a{total}".to_string()\n total += first.len\n', 'list': 'total += list(3).len\n'}
count = itertools.count(2)


def made(k):
    i = next(count)
    return re.sub(r'\bN\b', str(i % 5 + 2), MADE[k]).replace('itI', 'it%d' % i)


def used(k, v):
    return re.sub(r'\bV\b', v, USED[k])


P = {}
for t, a, b, al in itertools.product(BEFORE, MADE, MADE, ('Arena', 'Heap')):
    x, y, z = made(a), made(b), made(b)
    P[t, a, b, al, 'in out'] = BEFORE[t] + '{ PROVIDE %s\n %s }\n %s' % (al, x, y)
    P[t, a, b, al, 'out in'] = BEFORE[t] + '%s\n { PROVIDE %s\n %s }' % (x, al, y)
    P[t, a, b, al, 'in in'] = BEFORE[t] + '{ PROVIDE Arena\n %s }\n { PROVIDE %s\n %s }' % (x, al, y)
    P[t, a, b, al, 'in in out'] = BEFORE[t] + '{ PROVIDE Arena\n %s\n { PROVIDE %s\n %s }\n %s }' % (x, al, y, z)
for a, b, al in itertools.product(USED, USED, ('Arena', 'Heap')):
    x, y = used(a, 'a'), used(b, 'b')
    P['used', a, b, al, 'a b'] = 'let a = gives(3)\n { PROVIDE %s\n let b = gives(2)\n %s\n %s }' % (al, x, y)
    P['used', a, b, al, 'b a'] = 'let a = gives(3)\n { PROVIDE %s\n let b = gives(2)\n %s\n %s }' % (al, y, x)
    P['used', a, b, al, 'after'] = 'let a = gives(3)\n { PROVIDE %s\n let b = gives(2)\n %s }\n %s' % (al, y, x)


def run(name, text, compiler, mode):
    f = D / (name.replace(' ', '_') + '.dream')
    f.write_text(HEAD + 'fn work() -> usize needs Alloc {\n var total = 0\n %s\n total }\nfn main() needs Out { provide Alloc = Heap {}\n Out.println("{work()} {work()}") }\n' % text)
    r = subprocess.run([compiler, 'run', mode, '--no-cache', str(f)], capture_output=True, text=True, errors='replace', stdin=subprocess.DEVNULL, timeout=120)
    e = re.search(r'error (E\d+)', r.stdout + r.stderr)
    return e[1] if e else r.stdout.strip() if r.returncode == 0 else 'stopped'


def one(k):
    name, mode = ' '.join(k), sys.argv[1] if len(sys.argv) > 1 else '--interp'
    right = run('one ' + name, re.sub(r'PROVIDE \w+', '', P[k]), NEW, mode)
    text = re.sub(r'PROVIDE (\w+)', r'provide Alloc = \1 {}', P[k])
    got = run('two ' + name, text, NEW, mode)
    old = run('old ' + name, text, OLD, mode) if OLD else None
    if got[0] != 'E':
        said = 'right' if got == right else 'WRONG'
    elif right[0] == 'E' and got == right:
        said = 'no program'
    else:
        said = 'refused ' + got
    if OLD and got[0] == 'E' and old[0] != 'E':
        said = 'LOST ' + got
    return said, name


found = collections.defaultdict(list)
with ThreadPoolExecutor(6) as ex:
    for said, name in ex.map(one, P):
        found[said].append(name)
for said, names in sorted(found.items()):
    print(len(names), said, names[:4])
sys.exit(any(s.startswith(('WRONG', 'LOST')) for s in found))
