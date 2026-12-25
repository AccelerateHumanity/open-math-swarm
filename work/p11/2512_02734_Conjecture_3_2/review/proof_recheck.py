"""Independent exact recheck of the proof of Conjecture 3.2 (arXiv:2512.02734).
Random symmetric rational B0 tensors (some with t_p different, non-minimal, positive off-diagonals).
Checks (3),(4) literally, then builds the explicit SOS from the proof and compares every
coefficient of the biquadratic form exactly."""
import random
from fractions import Fraction as F
from itertools import product
random.seed(20251202)
def run(m,n,mode):
    P=list(product(range(m),range(n))); N=m*n; a={}
    lo,hi={'mixed':(-5,5),'pos':(0,6),'neg':(-6,0)}[mode]
    for i,k in product(range(m),repeat=2):
        for j,l in product(range(n),repeat=2):
            if (i,j)==(k,l): continue
            orb=[(i,j,k,l),(k,j,i,l),(k,l,i,j),(i,l,k,j)]
            if orb[0] not in a:
                v=F(random.randint(lo,hi))
                for o in orb: a[o]=v
    slack=random.choice([0,0,1])
    for p in P:
        off=[a[p+q] for q in P if q!=p]
        s=sum(off,F(0)); b=max([F(0)]+off)   # need (s+d)/N >= b
        a[p+p]=N*b-s+slack*random.randint(0,4)
    R=range
    for i,j,k,l in product(R(m),R(n),R(m),R(n)):
        assert a[i,j,k,l]==a[k,j,i,l]==a[k,l,i,j]
    bar=lambda i,j,k,l: F(0) if (i,j)==(k,l) else a[i,j,k,l]
    for i,j in P:
        S=sum(sum(a[i,j,k,l] for l in R(n))+sum(a[i,l,k,j] for l in R(n)) for k in R(m))
        assert S/2>=0
        for k,l,h in product(R(m),R(n),R(n)):
            assert S/(2*N)>=max(bar(i,j,k,l),bar(i,h,k,j))
    t={p:sum(a[p+q] for q in P)/N for p in P}
    sq=[]  # (weight, coefficient dict)
    prev=F(0)
    for v in sorted(set(t.values())):
        sq.append((v-prev,{p:1 for p in P if t[p]>=v})); prev=v
    L={(p,q):a[p+q]-min(t[p],t[q]) for p in P for q in P}
    for p in P: sq.append((sum(L[p,q] for q in P),{p:1}))
    for x in R(N):
        for y in R(x): sq.append((-L[P[x],P[y]],{P[x]:1,P[y]:-1}))
    assert all(w>=0 for w,_ in sq)
    f={}
    def add(p,q,c):
        key=(tuple(sorted((p[0],q[0]))),tuple(sorted((p[1],q[1])))); f[key]=f.get(key,F(0))+c
    for p in P:
        for q in P: add(p,q,a[p+q])
    for w,c in sq:
        for p in c:
            for q in c: add(p,q,-w*c[p]*c[q])
    assert not any(f.values())
    return len(set(t.values()))>1
cnt=dis=0
for m,n in product(range(1,5),repeat=2):
    for mode in ('mixed','pos','neg'):
        for _ in range(40): dis+=run(m,n,mode); cnt+=1
print(cnt,"tensors ok;",dis,"with non-constant row means")
