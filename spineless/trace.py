import subprocess,sys,collections,re
b,op,shape,n=sys.argv[1:5]; sel=sys.argv[5:]
def run(k):
    t=subprocess.run(["./step","./"+b,op,shape,n,str(k)],capture_output=True,text=True).stderr.split("\n")
    return collections.Counter({int(l.split()[0],16):int(l.split()[1]) for l in t[1:] if l}),int(t[0].split()[1],16)
A,base=run(20); Z,_=run(60); A,Z=Z,A
A.subtract(Z)
d=subprocess.run(["objdump","-d","--no-show-raw-insn","-M","intel","./"+b],capture_output=True,text=True).stdout
low=min(int(m.group(1),16) for m in re.finditer(r"^\s*([0-9a-f]+):",d,re.M))
seg=subprocess.run(["readelf","-lW","./"+b],capture_output=True,text=True).stdout
v0=min(int(l.split()[2],16) for l in seg.splitlines() if l.strip().startswith("LOAD"))
name="";f=collections.Counter()
for l in d.splitlines():
    m=re.match(r"^([0-9a-f]+) <(.*)>:",l)
    if m: name=m.group(2); continue
    m=re.match(r"^\s+([0-9a-f]+):\s+(.*)",l)
    if m:
        w=A.get(int(m.group(1),16)-v0,0)/40
        f[name]+=w
        if sel and any(s in name for s in sel) and w: print("%5.2f %s"%(w,l.strip()))
if not sel:
    for x,y in f.most_common(14): print("%8.1f %s"%(y,x))
    print("%8.1f all"%sum(f.values()))
