import subprocess,sys
P="/usr/lib/linux-tools/6.8.0-117-generic/perf"
def run(b,op,shape,n,k):
    r=subprocess.run([P,"stat","-x,","-e","instructions:u,cycles:u","./"+b,op,shape,str(n),str(k)],capture_output=True,text=True)
    c=[int(l.split(",")[0]) for l in r.stderr.splitlines() if "," in l and l[0].isdigit()]
    return float(r.stdout.split()[0]),c
def measure(b,op,shape,n):
    k=20
    t,_=run(b,op,shape,n,k)
    k=max(20,min(2000000,int(1e8/max(t,20))))
    best=min(run(b,op,shape,n,k)[0] for _ in range(3))
    a=run(b,op,shape,n,k)[1]; z=run(b,op,shape,n,0)[1]
    return best,(a[0]-z[0])/k,(a[1]-z[1])/k
if __name__=="__main__":
    ops=sys.argv[1].split(","); shapes=sys.argv[2].split(","); ns=[int(x) for x in sys.argv[3].split(",")]; bs=sys.argv[4].split(",")
    for sh in shapes:
        for op in ops:
            for n in ns:
                print(f"{sh:6} {op:9} {n:>7}  "+"  |  ".join(f"{b[-1]}: {t:>11.1f} ns {i:>11.0f} instr {c:>11.0f} cyc" for b in bs for t,i,c in [measure(b,op,sh,n)]),flush=True)
