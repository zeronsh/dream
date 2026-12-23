import subprocess,sys,os,re,concurrent.futures as c,tempfile,shutil
folder,listing=sys.argv[1:3]
dream=os.environ.get("DREAM","dream")
def cases(p):
    for block in open(p).read().split("\n%%\n"):
        if not block.strip(): continue
        head,old,new=[],[],[]; parts=[head,old,new]; k=0
        for line in block.strip("\n").split("\n"):
            if line=="--": k+=1
            else: parts[k].append(line)
        head,old,new=("\n".join(x) for x in parts)
        f,name=head.strip().split(" ",1); yield f,name,old,new
def copy(to):
    for x in os.listdir(folder):
        if x.endswith(".dream") and x[0]!=".": shutil.copy(os.path.join(folder,x),to)
def check(d,*more):
    r=subprocess.run([dream,"check","-j","2",*more,"main.dream"],cwd=d,capture_output=True,text=True,timeout=400)
    m=re.search(r"error (E\d+): (.*)",r.stdout+r.stderr); code=m.group(1) if m else ""
    ok="refused" if r.returncode and code[:3]=="E07" else ("ACCEPTED" if r.returncode==0 else "BROKEN")
    return ok,(m.group(0)[:110] if m else "")
warm=tempfile.mkdtemp(prefix="warm_"); copy(warm)
assert check(warm,"--no-cache")[0]=="ACCEPTED","the program without a mistake is not accepted"
assert check(warm)[0]=="ACCEPTED"
def run(k):
    f,name,old,new=k; d=tempfile.mkdtemp(prefix="mut_"); shutil.copytree(warm,d,dirs_exist_ok=True)
    p=os.path.join(d,f); s=open(p).read()
    if s.count(old)<1: shutil.rmtree(d); return name,"NOT FOUND",""
    open(p,"w").write(s.replace(old,new,1))
    r=check(d)
    if r[0]!="refused": r=check(d,"--no-cache")
    if r[0]=="ACCEPTED":
        o=subprocess.run([dream,"check","-O","-j","2","--no-cache","--emit=checks","main.dream"],cwd=d,capture_output=True,text=True)
        left=[l for l in (o.stdout+o.stderr).splitlines() if ".dream:" in l and "random.dream" not in l]
        if left: r=("LEFT",left[0][:110])
    shutil.rmtree(d); return (name,)+r
with c.ThreadPoolExecutor(int(os.environ.get("JOBS","4"))) as e: rs=list(e.map(run,cases(listing)))
shutil.rmtree(warm)
for n,o,m in rs: print(f"{o:9} {n:44} {m}")
print(sum(o=="refused" for _,o,_ in rs),"of",len(rs),"refused")
