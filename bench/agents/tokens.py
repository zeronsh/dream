import json,glob,re,sys,statistics as st
sys.path.insert(0,'/home/user/arena')
from grade import grade,stats
want=sys.argv[1]; verbose=len(sys.argv)>2 and sys.argv[2]=='v'; only=re.compile(sys.argv[3] if len(sys.argv)>3 else '.')
rows={}
for f in glob.glob('/home/user/.claude/projects/-home-user-dream/*/subagents/workflows/*/agent-*.jsonl'):
    run=None; out=0; seen=set(); read=0; ctx=0; turns=0; bad=[]
    for l in open(f):
        try: r=json.loads(l)
        except: continue
        m=r.get('message') or {}
        c=m.get('content')
        if run is None and r.get('type')=='user':
            x=re.search(r'arena/runs/((\w+)-\w+)/TASK',json.dumps(c)); 
            if not x or x[2]!=want: break
            run=x[1]
        if r.get('type')=='assistant':
            u=m.get('usage') or {}
            if m.get('id') not in seen:
                seen.add(m.get('id')); turns+=1
            out=out; 
            last=(m.get('id'),u)
            rows.setdefault(run,{}).setdefault('u',{})[m.get('id')]=u
            for b in c or []:
                if b.get('type')=='tool_use':
                    s=json.dumps(b['input'])
                    if re.search(r'dream-notes|/home/user/dream\b|arena/(tasks|grade|start|ref|log)|strings |arena/runs/(?!'+run+')',s): bad.append(s[:200])
        elif r.get('type')=='user' and isinstance(c,list):
            for b in c:
                if b.get('type')=='tool_result':
                    read+=len(json.dumps(b.get('content'),ensure_ascii=False))
    if run: rows[run].update(read=read,turns=turns,bad=bad)
T=[]
for run in sorted(rows):
    if not only.search(run.split('-')[1]): continue
    r=rows[run]; us=r['u'].values()
    out=sum(u.get('output_tokens',0) for u in us)
    inp=sum(u.get('input_tokens',0)+u.get('cache_read_input_tokens',0)+u.get('cache_creation_input_tokens',0) for u in us)
    s=stats(run); T.append((s[0],s[1],s[2],r['read']//4,r['turns'],out,inp))
    if verbose: print(run,'calls %d compiles %d rejected %d | tool tokens read %d turns %d out %d input-total %d'%T[-1])
    for b in r['bad']: print('  SUSPECT',b)
names=['calls','compiles','rejected','tokens read','turns','tokens written','input total']
for i,n in enumerate(names): v=[t[i] for t in T]; print(f'{n:15} total {sum(v):>9} median {st.median(v):>8} max {max(v)}')
print(len(T),'runs')
