# M odd. C(m,M-1)-C(m,M+1) = sum over classes (tournament, tight-edge flags) of [removed-voter gain - added-voter gain].
import sys, itertools
from math import factorial
from fractions import Fraction as Fr
from collections import defaultdict
m=int(sys.argv[1]); Mmax=int(sys.argv[2])
E=[(a,b) for a in range(m) for b in range(a+1,m)]
idx={e:i for i,e in enumerate(E)}
perms=list(itertools.permutations(range(m)))
def vec(p):
    pos={c:i for i,c in enumerate(p)}
    return tuple(1 if pos[a]<pos[b] else -1 for a,b in E)
R=[vec(p) for p in perms]
def val(d,a,b): return d[idx[(a,b)]] if a<b else -d[idx[(b,a)]]
from functools import lru_cache
clip=lambda D: tuple(max(-3,min(3,x)) for x in D)
@lru_cache(None)
def info(D):
    F=[]
    for a in range(m):
        L=[b for b in range(m) if b!=a and val(D,a,b)<0]
        if not L: return None
        if all(val(D,a,b)==-1 for b in L): F.append((a,tuple(L)))
    un=tuple(any(all(val(r,b,a)>0 for b in L) for a,L in F) for r in R)
    un2=sum(any(all(val(r,b,a)<0 for b in L) for a,L in F) for r in R)
    assert sum(un)==un2
    # canonical class
    key=min(tuple(val(D,p[a],p[b]) for a,b in E) for p in perms)
    return key,un,un2,len(F)
P={tuple([0]*len(E)):1}
def step(P):
    Q=defaultdict(int)
    for d,c in P.items():
        for r in R: Q[tuple(map(int.__add__,d,r))]+=c
    return Q
n=0; fm=factorial(m)
while n<Mmax:
    if n%2==0 and n>=2:
        M=n+1; gm=defaultdict(int); gp=defaultdict(int)
        for d,c in P.items():
            for j,r in enumerate(R):
                I=info(clip(tuple(map(int.__add__,d,r))))
                if I and I[3]: 
                    gm[I[0]]+=c*fm*I[1][j]; gp[I[0]]+=c*I[2]
        tot=sum(gm.values())-sum(gp.values())
        print("M=",M,"C(m,M-1)-C(m,M+1)=",tot/fm**(M+1), "neg classes:",sum(gm[k]<gp[k] for k in gm),"of",len(gm))
        if len(gm)<60:
            for k in sorted(gm): print("   ",k,info(k)[3],"%.3e"%((gm[k]-gp[k])/fm**(M+1)), "%.4f"%(gm[k]/gp[k]))
    P=step(P); n+=1; print(n,len(P),flush=True)
