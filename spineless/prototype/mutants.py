import subprocess,sys,os,re,concurrent.futures as c,tempfile,shutil
folder,listing=sys.argv[1:3]
def cases(p):
    for block in open(p).read().split("\n%%\n"):
        if not block.strip(): continue
        head,old,new=[],[],[]; parts=[head,old,new]; k=0
        for line in block.strip("\n").split("\n"):
            if line=="--": k+=1
            else: parts[k].append(line)
        head,old,new=("\n".join(x) for x in parts)
        f,name=head.strip().split(" ",1); yield f,name,old,new
def run(k):
    f,name,old,new=k; d=tempfile.mkdtemp(prefix="mut_")
    for x in os.listdir(folder):
        if x.endswith(".dream") and x[0]!=".": shutil.copy(os.path.join(folder,x),d)
    p=os.path.join(d,f); s=open(p).read()
    if s.count(old)<1: return name,"NOT FOUND",""
    open(p,"w").write(s.replace(old,new,1))
    r=subprocess.run([os.environ.get("DREAM","dream"),"check","-j","2","--no-cache","main.dream"],cwd=d,capture_output=True,text=True,timeout=400)
    o=r.stdout+r.stderr; m=re.search(r"error (E\d+): (.*)",o); shutil.rmtree(d)
    code=m.group(1) if m else ""
    ok="refused" if r.returncode and code[:3]=="E07" else ("ACCEPTED" if r.returncode==0 else "BROKEN")
    return name,ok,(m.group(0)[:110] if m else "")
with c.ThreadPoolExecutor(int(os.environ.get("JOBS","4"))) as e: rs=list(e.map(run,cases(listing)))
for n,o,m in rs: print(f"{o:9} {n:44} {m}")
print(sum(o=="refused" for _,o,_ in rs),"of",len(rs),"refused")
