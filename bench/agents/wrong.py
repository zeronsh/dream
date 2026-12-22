import json,sys,glob,re,collections
c=collections.Counter(); ex={}
for f in glob.glob(f'/home/user/arena/log/{sys.argv[1]}-*.jsonl'):
    prev=''
    for l in open(f):
        r=json.loads(l); e=r['err']
        if e==prev: continue
        prev=e
        for m in list(re.finditer(r'error\[?\s?(E\d+)\]?: (.*)\n(?: *--> .*\n *\|\n *\d+ \| (.*)|    (.*))?',e))[:6]:
            k=(m[1],re.sub(r'`[^`]*`','`_`',m[2])[:90]); c[k]+=1; ex.setdefault(k,[]).append((m[2][:110],(m[3] or m[4] or '').strip()[:90]))
n=int(sys.argv[2]) if len(sys.argv)>2 else 60
for k,v in c.most_common(n):
    print(v,*k)
    s=[]
    for x in ex[k]:
        if x not in s: s.append(x)
    for x in s[:int(sys.argv[3]) if len(sys.argv)>3 else 5]: print('     ',x[0],' <<',x[1])
