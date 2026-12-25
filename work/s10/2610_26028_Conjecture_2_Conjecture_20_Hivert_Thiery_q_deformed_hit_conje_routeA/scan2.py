# all irreducibles: S_lambda sits in Ind S^lambda and in Ind Lambda^{lambda'}; test the cheaper one.
import subprocess,sys,time
from math import gcd
from functools import lru_cache
H='/root/lab/tmp/hit'
def parts(n,m=None):
    m=m or n
    if n==0: yield []; return
    for a in range(min(n,m),0,-1):
        for r in parts(n-a,a): yield [a]+r
def conj(l): return [sum(1 for x in l if x>i) for i in range(l[0])]
def ser(bl,D):
    h=[0]*(D+1); sh=sum(b*(-b-1)//-2 if False else (abs(b)*(abs(b)-1)//2) for b in bl if b<0)
    if sh<=D: h[sh]=1
    for b in bl:
        for i in range(1,abs(b)+1):
            for j in range(i,D+1): h[j]+=h[j-i]
    return h
def bad(n):   # candidates conjectured (HT or DM) nonsingular, not covered by Theorem 25
    out=[]
    for r in range(2,n+1):
        for s in range(1,n):
            if gcd(r,s)>1: continue
            if any(m*s>=n and m*r<=n for m in range(1,n+1)): continue
            out.append((s,r))
    return out
n=int(sys.argv[1]); cap=int(sys.argv[2]); extra=int(sys.argv[3]); T=time.time()
top=n*(n-1)//2+extra
print('mu list',bad(n))
seen=set()
for l in parts(n):
    best=None
    for bl in (l,[-x for x in conj(l)]):
        D=top; h=ser(bl,top)
        while h[D]>cap: D-=1
        if best is None or D>best[0]or(D==best[0] and h[D]<best[1]): best=(D,h[D],bl)
    D,N,bl=best
    res=[]
    for s,r in bad(n):
        o=subprocess.run([H,str(D),str(-s),str(r)]+[str(b) for b in bl],capture_output=True,text=True).stdout
        if 'ok' not in o: print(o.strip(),flush=True)
    print(l,'via',bl,'deg<=',D,'N',N,'t=%d'%(time.time()-T),flush=True)
