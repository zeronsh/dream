import sys
BIG=0x3fffffff
class Box: pass
def clamp(lo,v,hi): return max(lo,min(v,hi))
def span(k,d):
    lo,hi,p=k.style[3*d:3*d+3]; m=2*k.style[9]
    return lo+m,hi+m,p
def wide(t): return min(sum(words[t])+space*(len(words[t])-1),BIG) if t<len(words) and words[t] else 0
def tall(t,room):
    if t>=len(words) or not words[t]: return 0
    rows=[[]]
    for w in words[t]:
        if rows[-1] and sum(rows[-1])+w+space*len(rows[-1])>room: rows.append([])
        rows[-1].append(w)
    return len(rows)*line_height
def natural(b,d):
    for k in b.kids: natural(k,d)
    lo,hi,_=span(b,d); pad,gap,row,m=b.style[6:10]; pad+=m
    s=[k.n[d] for k in b.kids]
    line=bool(row)==(d==0)
    b.n[d]=clamp(lo,2*pad+b.words[d]+(sum(s)+gap*max(0,len(s)-1) if line else max(s,default=0)),hi)
def final(b,d,v):
    b.f[d]=v; inner,gap,row,m,along,across=b.style[6:]; pad=inner+m; line=bool(row)==(d==0)
    room=v-2*pad-b.words[d]-(gap*max(0,len(b.kids)-1) if line else 0)
    sp=[(k.n[d],)+span(k,d) for k in b.kids]
    if line:
        f=lambda t:[clamp(lo,n+p*t,hi) for n,lo,hi,p in sp]
        t=-BIG
        for bit in range(31,-1,-1):
            if t+(1<<bit)<=BIG and sum(f(t+(1<<bit)))<=room: t+=1<<bit
        out=f(t)
    else: out=[clamp(lo,room,hi) if p else n for n,lo,hi,p in sp]
    out=[o if p else n for (n,lo,hi,p),o in zip(sp,out)]
    move=lambda way,spare: [0,spare//2,spare][way]
    at=move(along,room-sum(out)) if line else 0
    for k,(n,lo,hi,p),o in zip(b.kids,sp,out):
        k.at[d]=inner+k.style[9]+(at if line else move(across,room-o))
        at+=o+gap
        final(k,d,o)
def lay(b):
    for k in every(b): k.words[0]=wide(k.text)
    natural(b,0); final(b,0,b.n[0])
    for k in every(b): k.words[1]=tall(k.text,max(0,k.f[0]-2*(k.style[6]+k.style[9])))
    natural(b,1); final(b,1,b.n[1])
    for k in every(b): k.w,k.h=(x-2*k.style[9] for x in k.f); k.x,k.y=k.at
def new(style):
    b=Box(); b.style=style; b.kids=[]; b.up=None; b.n=[0,0]; b.f=[0,0]; b.at=[0,0]; b.words=[0,0]; b.text=99; return b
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
moves=[0,0]; here={}
for l in open(sys.argv[1]):
    p=l.split(); n=list(map(int,p[1:]))
    if p[0]=="box": seen[n[0]]=tuple(n[1:]); boxes+=1; continue
    close()
    if p[0]=="new": root=new(n); at={0:root}
    elif p[0]=="font": space,line_height=n; words=[]
    elif p[0]=="text": words.append(n)
    elif p[0]=="write": at[n[0]].text=n[1]
    elif p[0]=="add":
        s,up,left=n[:3]; b=new(n[3:]); b.up=at[up]; k=at[up].kids
        k.insert(0 if left==0 else k.index(at[left])+1,b); at[s]=b
    elif p[0]=="remove": b=at[n[0]]; b.up.kids.remove(b)
    elif p[0]=="shift":
        b=at[n[0]]; k=b.up.kids; k.remove(b); k.insert(0 if n[1]==0 else k.index(at[n[1]])+1,b); moves[0]+=1
    elif p[0]=="bring":
        s,up,left=n[:3]; b=at[s]; b.up.kids.remove(b); b.up=at[up]; k=b.up.kids
        k.insert(0 if left==0 else k.index(at[left])+1,b); moves[1]+=1; carried={id(x) for x in every(b)}
    elif p[0]=="goes": here[n[1]]=at[n[0]]; assert id(at[n[0]]) in carried
    elif p[0]=="gone": assert len(here)==len(carried); at.update(here); here={}
    elif p[0]=="style": at[n[0]].style=n[1:]
    elif p[0]=="look": lay(root); looks+=1; seen={}
close(); print(looks,"layouts,",boxes,"boxes agree,",*moves,"moves")
