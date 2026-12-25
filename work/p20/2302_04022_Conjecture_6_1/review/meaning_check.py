"""Independent check of the meaning of Swarm.Statement.
A: for n=5,6 the trace on C[S_n]*(row sum * signed column sum), as defined in the Lean file, equals the
   Murnaghan-Nakayama character chi_zeta on every cycle class (all partitions).
B: n=23, I={19,22,23}: eigenvalues of ALL partitions; which attain the second largest one."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations
from math import factorial as f, comb
def parts(n,m=None):
    m=m or n
    if n==0: yield (); return
    for a in range(min(n,m),0,-1):
        for r in parts(n-a,a): yield (a,)+r
@lru_cache(None)
def dim(z):
    n=sum(z); c=[sum(1 for a in z if a>j) for j in range(z[0])] if z else []
    p=1
    for i,a in enumerate(z):
        for j in range(a): p*=a-j+c[j]-i-1
    return f(n)//p
def chi(z,k):               # value at a k-cycle: beta-numbers
    L=len(z); b=[z[i]+L-1-i for i in range(L)]; s=0
    for i,x in enumerate(b):
        y=x-k
        if y<0 or y in b: continue
        h=sum(1 for t in b if y<t<x)
        nb=sorted(b[:i]+b[i+1:]+[y],reverse=True)
        s+=(-1)**h*dim(tuple(v for v in (nb[j]-(L-1-j) for j in range(L)) if v))
    return s
def sign(p):
    s=1;seen=set()
    for a in range(len(p)):
        l=0
        while a not in seen: seen.add(a);a=p[a];l+=1
        if l and l%2==0:s=-s
    return s
def lean(z,k):
    n=sum(z);P=list(permutations(range(n)))
    row=[i for i,a in enumerate(z) for _ in range(a)];col=[j for a in z for j in range(a)]
    R=[p for p in P if all(row[p[a]]==row[a] for a in range(n))]
    C=[(q,sign(q)) for q in P if all(col[q[a]]==col[a] for a in range(n))]
    c={}
    for p in R:
        for q,s in C:
            t=tuple(p[q[a]] for a in range(n)); c[t]=c.get(t,0)+s
    def inv(p):
        r=[0]*n
        for i,v in enumerate(p): r[v]=i
        return tuple(r)
    m=sum(v*c.get(inv(t),0) for t,v in c.items())   # c*c=m*c
    # projector on the left ideal is x->x*c/m; trace of x->g*x*c/m
    g=tuple((a+1)%k if a<k else a for a in range(n)); gi=inv(g); s=0
    for h in P:
        hi=inv(h); s+=c.get(tuple(hi[gi[h[a]]] for a in range(n)),0)
    return F(s,m)
for n in (5,6):
    for z in parts(n):
        for k in range(1,n+1):
            want=dim(z) if k==1 else chi(z,k)
            assert lean(z,k)==want,(z,k)
    print("A ok n =",n)
n,I=23,(19,22,23)
ev={z:sum(F(comb(n,k)*f(k-1)*chi(z,k),dim(z)) for k in I) for z in parts(n)}
deg=sum(comb(n,k)*f(k-1) for k in I)
top=sorted(ev.items(),key=lambda t:-t[1])[:8]
print("partitions",len(ev),"degree",deg)
for z,v in top: print(v,z)
