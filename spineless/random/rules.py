import sys
BIG=0x3fffffff
class Box: pass
def lay(b):
    w=[lay(k) for k in b.kids]
    a,B,c,d,pad,gap,row=b.style
    ws=[x for x,_ in w]; hs=[y for _,y in w]
    g=gap*max(0,len(w)-1)
    iw=sum(ws)+g if row else max(ws,default=0)
    ih=max(hs,default=0) if row else sum(hs)+g
    b.w=min(max(iw+2*pad,a),max(a,B)); b.h=min(max(ih+2*pad,c),max(c,d))
    at=pad
    for k in b.kids:
        k.x,k.y=(at,pad) if row else (pad,at)
        at+=(k.w if row else k.h)+gap
    return b.w,b.h
def new(style):
    b=Box(); b.style=style; b.kids=[]; b.up=None; b.x=b.y=0; return b
looks=boxes=0; at={}; seen=None
def every(b):
    yield b
    for k in b.kids: yield from every(k)
def close():
    global seen
    if seen is None: return
    want={id(b):b for b in every(root)}
    assert len(seen)==len(want),("count",len(seen),len(want))
    for s,v in seen.items():
        b=at[s]; assert id(b) in want and v==(b.w,b.h,b.x,b.y),(looks,s,v,(b.w,b.h,b.x,b.y))
    seen=None
for l in open(sys.argv[1]):
    p=l.split(); n=list(map(int,p[1:]))
    if p[0]=="box": seen[n[0]]=tuple(n[1:]); boxes+=1; continue
    close()
    if p[0]=="new": root=new(n); at={0:root}
    elif p[0]=="add":
        s,up,left=n[:3]; b=new(n[3:]); b.up=at[up]; k=at[up].kids
        k.insert(0 if left==0 else k.index(at[left])+1,b); at[s]=b
    elif p[0]=="remove": b=at[n[0]]; b.up.kids.remove(b)
    elif p[0]=="style": at[n[0]].style=n[1:]
    elif p[0]=="look": lay(root); looks+=1; seen={}
close(); print(looks,"layouts,",boxes,"boxes agree")
