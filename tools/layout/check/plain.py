import sys, ast
LIMIT = 0x3fffffff
class B: pass
def clamp(lo, hi, v): return lo if v < lo else hi if v > hi else v
def lay(boxes, root, W, H, words):
    def lines(ws, room):
        if not ws: return 0
        used, n = ws[0], 1
        for w in ws[1:]:
            if used + 4 + w <= room: used += 4 + w
            else: used, n = w, n + 1
        return 18 * n
    def outer(b, ax): return (b.s[ax][0] + 2*b.margin, b.s[ax][1] + 2*b.margin, b.s[ax][2])
    def text(b): return words[(b.text + b.hole % 64) % len(words)] if words else []
    for ax in (0, 1):
        order = []
        st = [root]
        while st:
            x = st.pop(); order.append(x); st.extend(boxes[x].kids)
        for x in reversed(order):
            b = boxes[x]
            ks = [boxes[k].nat[ax] for k in b.kids]
            if b.row == (ax == 0): c = sum(ks) + max(0, len(ks)-1) * b.gap
            else: c = max(ks, default=0)
            if b.text >= 0:
                t = text(b)
                if ax == 0: c += max(0, sum(t) + 4*(len(t)-1)) if t else 0
                else: c += lines(t, max(0, b.size[0] - 2*(b.margin+b.padding)))
            lo, hi, _ = outer(b, ax)
            b.nat[ax] = clamp(lo, hi, c + 2*(b.margin+b.padding))
        boxes[root].size[ax] = (W, H)[ax]
        for x in order:
            b = boxes[x]
            inner = b.size[ax] - 2*(b.margin+b.padding)
            line = b.row == (ax == 0)
            got, pulls = {}, []
            for k in b.kids:
                q = boxes[k]; lo, hi, p = outer(q, ax)
                if p < 0: got[k] = clamp(lo, hi, clamp(0, LIMIT, inner) * -p // 10000)
                elif p == 0: got[k] = q.nat[ax]
                elif not line: got[k] = clamp(lo, hi, inner)
                else: pulls.append((k, lo, hi, p, q.nat[ax]))
            if pulls:
                left = inner - max(0, len(b.kids)-1) * b.gap - sum(got.values())
                f = lambda t: sum(clamp(lo, hi, n + p*t) for _, lo, hi, p, n in pulls)
                ends = sorted({-LIMIT, LIMIT} | {clamp(-LIMIT, LIMIT, e + d) for _, lo, hi, p, n in pulls for e in ((lo-n)//p, (hi-n)//p) for d in (0, 1)})
                t = -LIMIT
                for a, c in zip(ends, ends[1:]):
                    if f(c) <= left: t = c; continue
                    if f(a) <= left:
                        l, h = a, c
                        while l + 1 < h:
                            m = (l + h) >> 1
                            if f(m) <= left: l = m
                            else: h = m
                        t = l
                    break
                for k, lo, hi, p, n in pulls: got[k] = clamp(lo, hi, n + p*t)
            for k in b.kids: boxes[k].size[ax] = got[k]
    boxes[root].at = [0, 0]
    st = [root]
    while st:
        b = boxes[st.pop()]
        near = b.margin + b.padding
        m, c = (0, 1) if b.row else (1, 0)
        inner = [b.size[0] - 2*near, b.size[1] - 2*near]
        sp = {'Start': lambda s: 0, 'Center': lambda s: s // 2, 'End': lambda s: s}
        total = sum(boxes[k].size[m] for k in b.kids) + b.gap * (len(b.kids) - 1)
        at = sp[b.along](inner[m] - total)
        for k in b.kids:
            q = boxes[k]
            q.at = [0, 0]
            q.at[m] = b.at[m] + near + at
            q.at[c] = b.at[c] + near + sp[b.across](inner[c] - q.size[c])
            at += q.size[m] + b.gap
            st.append(k)
def main():
    pages = n = shares = 0
    boxes, words = {}, []
    def check():
        nonlocal pages, n
        if not boxes: return
        lay(boxes, 0, W, H, words)
        for i, b in boxes.items():
            if b.at + b.size != b.want: print('differs', seed, i, b.at + b.size, b.want); sys.exit(1)
        pages += 1; n += len(boxes)
    for l in sys.stdin:
        p = l.split(' ', 1)
        if p[0] == 'page':
            check(); seed, W, H = map(int, p[1].split()); boxes, words = {}, []
        elif p[0] == 'text': words.append(ast.literal_eval(p[1].split(' ', 1)[1]))
        elif p[0] == 'box':
            f = p[1].split(' ', 19)
            b = B(); v = list(map(int, f[1:12]))
            b.text, b.hole = v[0], v[1]; b.s = (tuple(v[2:5]), tuple(v[5:8])); b.margin, b.padding, b.gap = v[8:11]
            b.row = f[12] == 'Row'; b.along, b.across = f[13], f[14]
            b.want = list(map(int, f[15:19])); b.kids = ast.literal_eval(f[19]); b.nat = [0, 0]; b.size = [0, 0]; b.at = [0, 0]
            shares += (b.s[0][2] < 0) + (b.s[1][2] < 0)
            boxes[int(f[0])] = b
    check()
    print(pages, 'pages', n, 'boxes', shares, 'shares: all the same')
if __name__ == '__main__': main()
