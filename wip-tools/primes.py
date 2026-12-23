from fractions import Fraction
def isp(n):
    if n%2==0: return False
    d=n-1;s=0
    while d%2==0:d//=2;s+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x=pow(a,d,n)
        if x in(1,n-1):continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1:break
        else:return False
    return True
K=24
ps=[];k=(2**50-1)>>K
while len(ps)<3:
    p=(k<<K)+1
    if isp(p): ps.append(p)
    k-=1
import math
print([ (p,(1<<50)-p, math.log2(p)) for p in ps]); print(math.log2(ps[0]*ps[1]*ps[2]))
def root(p):
    for g in range(3,200):
        r=pow(g,(p-1)>>K,p)
        if pow(r,1<<(K-1),p)==p-1: return r
c=lambda x,p: x-p if x>p//2 else x
out=[]
P=ps[0]*ps[1]
for i,p in enumerate(ps):
    r=root(p)  # order 2^24
    g=[]
    for k in range(0,K-1): # g_k order 2^(k+2)
        g.append(c(pow(r,1<<(K-(k+2)),p),p))
    out.append((p,g))
    print("p",i,p,"err of inverse in units of 2^-53:",float(abs(Fraction(1.0/p)*p-1)*2**53))
fmt=lambda xs:', '.join(f'{x}.0' for x in xs)
s=''
for p,g in out: s+=f'    [{fmt(g)}],\n'
open('/home/user/work/roots.txt','w').write(s)
print(s[:300])
p1,p2,p3=ps
print("inv12",c(pow(p1,-1,p2),p2),"inv123",c(pow(p1*p2,-1,p3),p3),"inv23",c(pow(p2,-1,p3),p3)); print("M",P&(2**64-1),P>>64, "p1",p1)
