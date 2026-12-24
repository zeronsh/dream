import random, subprocess, sys, tempfile, re, json
from plain import B, lay
R = random.Random(int(sys.argv[1])); N = int(sys.argv[2])
CH = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'
BIG = 0x1fffffff
pages, html = [], []
def make(depth, boxes, root):
    i = len(boxes); b = B(); boxes[i] = b
    b.text = -1; b.hole = 0; b.nat = [0, 0]; b.size = [0, 0]; b.at = [0, 0]
    b.margin = R.choice([0, 0, 4]); b.padding = R.choice([0, 6, 10]); b.gap = R.choice([0, 8]); b.row = R.random() < .5
    b.along = R.choice(['Start', 'Center', 'End']); b.across = R.choice(['Start', 'Center', 'End'])
    lo = max(2 * b.padding, R.choice([0, 0, 20, 60])) ; k = R.random()
    if root: w = (0, BIG, 0)
    elif k < .3: a = R.randrange(20, 160); w = (a, a, 0)
    elif k < .7: w = (lo, R.choice([BIG, 300]), -R.choice([1000, 2500, 3333, 5000, 7500, 10000]))
    elif k < .85: w = (lo, R.choice([BIG, 300]), 1)
    else: w = (lo, BIG, 0)
    b.s = (w, (10, BIG, 0)); b.kids = []
    if depth: b.kids = [make(depth - 1, boxes, False) for _ in range(R.randrange(0, 4))]
    if b.row:
        fills = [k for k in b.kids if boxes[k].s[0][2] > 0]
        for k in fills[1:]: boxes[k].s = ((40, 40, 0), boxes[k].s[1])
    return i
AL = {'Start': 'flex-start', 'Center': 'center', 'End': 'flex-end'}
def show(boxes, i, up):
    b = boxes[i]; lo, hi, p = b.s[0]; m = 2 * b.margin
    st = f'display:flex;box-sizing:border-box;flex-direction:{"row" if b.row else "column"};gap:{b.gap}px;padding:{b.padding}px;margin:{b.margin}px;justify-content:{AL[b.along]};align-items:{AL[b.across]};min-height:10px;'
    if up is None: st += f'width:{W - m}px;'
    else:
        st += f'min-width:{lo}px;' + ('' if hi == BIG else f'max-width:{hi}px;')
        if p < 0: st += f'width:calc({-p/100}% - {m}px);flex:0 0 auto;'
        elif p == 0: st += ('width:%dpx;' % lo if lo == hi else 'width:max-content;') + 'flex:0 0 auto;'
        elif boxes[up].row: st += 'width:max-content;flex:1 1 auto;'
        else: st += f'width:calc(100% - {m}px);flex:0 0 auto;'
    return f'<div style="{st}">' + ''.join(show(boxes, k, i) for k in b.kids) + '</div>'
for n in range(N):
    boxes = {}; make(3, boxes, True); W = R.randrange(200, 900)
    lay(boxes, 0, W, 4000, [])
    order = []
    st = [0]
    while st: x = st.pop(); order.append(x); st.extend(reversed(boxes[x].kids))
    pages.append((boxes, order, W)); html.append(f'<section style="position:absolute;left:0;top:0">{show(boxes, 0, None)}</section>')
js = 'document.title="x";const o=[...document.querySelectorAll("section")].map(s=>[...s.querySelectorAll("div")].map(d=>{const r=d.getBoundingClientRect();return [r.left,r.width]}));document.body.innerHTML="<pre>"+JSON.stringify(o)+"</pre>"'
with tempfile.TemporaryDirectory(dir='/tmp/lay') as t:
    open(t + '/a.html', 'w').write('<!doctype html><body style="margin:0">' + ''.join(html) + f'<script>{js}</script>')
    out = subprocess.run([CH, '--headless=new', '--disable-gpu', '--no-first-run', '--disable-extensions', '--disable-background-networking', '--disable-sync', '--user-data-dir=' + t + '/u', '--dump-dom', 'file://' + t + '/a.html'], capture_output=True, text=True, timeout=120).stdout
got = json.loads(re.search(r'<pre>(.*?)</pre>', out, re.S)[1])
worst = 0; bad = 0; tot = 0
for n, ((boxes, order, W), g) in enumerate(zip(pages, got)):
    for x, (l, w) in zip(order, g):
        b = boxes[x]; tot += 1
        d = max(abs(b.at[0] + b.margin - l), abs(b.size[0] - 2 * b.margin - w)); worst = max(worst, d)
        if d > 4:
            bad += 1
            if bad < 4: print('page', n, 'box', x, 'ours', b.at[0] + b.margin, b.size[0] - 2*b.margin, 'chrome', l, w, b.s[0], 'row' if b.row else 'col'); 
print(tot, 'boxes, worst difference', worst, 'px, more than 4 px:', bad)
