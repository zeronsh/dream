import subprocess,sys,os,glob,re,concurrent.futures
root=os.path.expanduser('~/work/maintree'); out='/tmp/icount'; os.makedirs(out,exist_ok=True)
vers={'old':root+'/target/fastrel/dream','new':os.path.expanduser('~/work/gate/target/fastrel/dream')}
groups=[os.path.basename(f)[:-6] for f in glob.glob(root+'/bench/kernels/*.dream') if 'common' not in f]
perf=(sorted(glob.glob('/usr/lib/linux-tools*/*/perf'))+['perf'])[0]
def kern(g): return [k for k in re.findall(r'(?:VALUE|EFFECT)\("(\w+)"',open(f'{root}/bench/kernels/{g}.c').read()) if k!='none']
def build(a):
    v,g=a; r=subprocess.run([vers[v],'build','--release','--no-cache','--cpu=native',f'{g}.dream','-o',f'{out}/{g}.{v}'],cwd=root+'/bench/kernels',capture_output=True,text=True)
    if r.returncode: print('build',v,g,r.stderr[:300])
def count(a):
    v,g,k=a; r=subprocess.run([perf,'stat','-x,','-e','instructions:u',f'{out}/{g}.{v}',k,'40','4000'],capture_output=True,text=True)
    m=[l for l in r.stderr.splitlines() if 'instructions' in l]; return int(m[0].split(',')[0]) if m else 0
with concurrent.futures.ThreadPoolExecutor(4) as ex:
    list(ex.map(build,[(v,g) for v in vers for g in groups]))
    same=[g for g in groups if open(f'{out}/{g}.old','rb').read()==open(f'{out}/{g}.new','rb').read()]
    print('identical programs:',len(same),'of',len(groups),same)
    for g in groups:
        if g in same: continue
        ks=kern(g); o=list(ex.map(count,[('old',g,k) for k in ks])); n=list(ex.map(count,[('new',g,k) for k in ks]))
        for k,x,y in zip(ks,o,n):
            if x and abs(y/x-1)>.005: print(g,k,x,y,round(y/x,3))
print('kernels',sum(len(kern(g)) for g in groups),'instructions old',sum(count(('old',g,k)) for g in groups[:3] for k in kern(g)))
progs=[f for f in glob.glob(root+'/bench/programs/*.dream')]
def prog(f):
    n=os.path.basename(f)[:-6]; r=[]
    for v in vers:
        b=subprocess.run([vers[v],'build','--release','--no-cache',f,'-o',f'{out}/p_{n}.{v}'],capture_output=True,text=True)
        if b.returncode: return n,b.stderr[:200]
        try: q=subprocess.run([perf,'stat','-x,','-e','instructions:u',f'{out}/p_{n}.{v}'],capture_output=True,text=True,timeout=60)
        except subprocess.TimeoutExpired: return n,'slow'
        m=[l for l in q.stderr.splitlines() if 'instructions' in l]; r.append(int(m[0].split(',')[0]))
    return n,r[0],r[1],round(r[1]/r[0],4)
with concurrent.futures.ThreadPoolExecutor(4) as ex:
    for x in ex.map(prog,progs): print(*x)
