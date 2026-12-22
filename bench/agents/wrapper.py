#!/usr/bin/env python3
import os, subprocess, sys, time, json
here = os.path.realpath(os.getcwd())
root = '/home/user/arena/runs/'
run = here[len(root):].split('/')[0] if here.startswith(root) else 'none'
real = '/home/user/arena/bin/real-' + run.split('-')[0]
t = time.time()
data = None if sys.stdin is None or sys.stdin.isatty() else None
p = subprocess.Popen([real] + sys.argv[1:], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
import threading
out = [b'', b'']
def pump(i, f, to):
    while True:
        d = f.read1(65536)
        if not d: break
        out[i] += d
        if len(out[i]) < 4000000:
            to.write(d); to.flush()
ts = [threading.Thread(target=pump, args=(0, p.stdout, sys.stdout.buffer)), threading.Thread(target=pump, args=(1, p.stderr, sys.stderr.buffer))]
[x.start() for x in ts]
try: code = p.wait(timeout=60)
except subprocess.TimeoutExpired:
    p.kill(); code = 124; sys.stderr.write('killed after 60 seconds\n')
[x.join() for x in ts]
with open('/home/user/arena/log/' + run + '.jsonl', 'a') as f:
    f.write(json.dumps(dict(t=t, args=sys.argv[1:], code=code, out=out[0].decode(errors='replace')[:20000], err=out[1].decode(errors='replace')[:20000], n=len(out[0]) + len(out[1]))) + '\n')
sys.exit(code if code >= 0 else 128 - code)
