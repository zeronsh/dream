import os, sys, shutil
sys.path.insert(0, '/home/user/arena')
from tasks import T
s = sys.argv[1]; ids = sys.argv[2:]
for t in T:
    if ids and t['id'] not in ids: continue
    d = f'/home/user/arena/runs/{s}-{t["id"]}'
    os.makedirs(d, exist_ok=True)
    for n, x in {**t['files'], **t['fixtures']}.items(): open(f'{d}/{n}', 'w').write(x)
    ex = ''
    for c in [c for c in t['cases'] if len(c['stdin']) + len(c['out']) < 400][:2]:
        ex += f"\nExample: arguments {c['args']}, standard input {c['stdin']!r}\n  standard output {c['out']!r}, exit status {c['exit']}" + (f", standard error contains {c['err']!r}" if c['err'] else '')
    open(f'{d}/TASK.txt', 'w').write(t['prompt'] + '\n' + ex + '\n')
