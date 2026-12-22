import json, os, re, subprocess, sys, tempfile, shutil
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, '/home/user/arena')
from tasks import BYID
def grade(run, program=None, real=None):
    s, id = run.split('-', 1); t = BYID[id]
    src = program or f'/home/user/arena/runs/{run}/main.dream'
    real = real or f'/home/user/arena/bin/real-{s}'
    if not os.path.exists(src): return 'no main.dream'
    text = open(src).read()
    for c in t['check']:
        if c[0] == 'has' and c[1] not in text: return f'lacks {c[1]}'
        if c[0] == 'lacks' and re.search(r'\b' + c[1] + r'\b', text): return f'uses {c[1]}'
    with tempfile.TemporaryDirectory() as d:
        shutil.copy(src, d + '/main.dream')
        for n, x in t['fixtures'].items(): open(f'{d}/{n}', 'w').write(x)
        if any(c[0] == 'tests' for c in t['check']):
            p = subprocess.run([real, 'test', 'main.dream'], cwd=d, capture_output=True, text=True, timeout=60)
            if p.returncode or 'test "' not in text: return 'dream test fails: ' + (p.stdout + p.stderr)[:200]
        p = subprocess.run([real, 'build', 'main.dream', '-o', 'prog'], cwd=d, capture_output=True, text=True, timeout=120)
        if p.returncode: return 'does not compile: ' + p.stderr[:300]
        for c in t['cases']:
            try: p = subprocess.run(['./prog'] + c['args'], cwd=d, input=c['stdin'].encode(), capture_output=True, timeout=20)
            except subprocess.TimeoutExpired: return f'timeout {c["args"]}'
            o, e = p.stdout.decode(errors='replace'), p.stderr.decode(errors='replace')
            if o != c['out'] or p.returncode != c['exit'] or c['err'] not in e or 'panic' in e:
                return f"args {c['args']} stdin {c['stdin'][:60]!r}: got {o[:200]!r} exit {p.returncode} err {e[:100]!r}, wanted {c['out'][:200]!r} exit {c['exit']} {c['err']!r}"
    return 'ok'
def stats(run):
    n = read = builds = failed = 0
    p = f'/home/user/arena/log/{run}.jsonl'
    if os.path.exists(p):
        for l in open(p):
            r = json.loads(l); n += 1; read += r['n']
            if r['args'][:1] and r['args'][0] in ('run', 'build', 'check', 'test'): builds += 1; failed += bool(re.search(r'error\[|error E\d{4}|"severity":"error"', r['err']))
    return n, builds, failed, read
if __name__ == '__main__':
    s = sys.argv[1]; ids = sys.argv[2:] or [i for i in BYID if os.path.isdir(f'/home/user/arena/runs/{s}-{i}')]
    runs = [f'{s}-{i}' for i in ids]
    st = [stats(r) for r in runs]
    with ThreadPoolExecutor(4) as x: res = list(x.map(grade, runs))
    for r, g, a in zip(runs, res, st): print(r, 'OK ' if g == 'ok' else 'BAD', 'calls %d compiles %d rejected %d read %d' % a, '' if g == 'ok' else g)
    print('solved', sum(g == 'ok' for g in res), 'of', len(res), 'calls', sum(a[0] for a in st), 'compiles', sum(a[1] for a in st), 'rejected', sum(a[2] for a in st), 'read', sum(a[3] for a in st))
