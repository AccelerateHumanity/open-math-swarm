"""Meaning review: reads the Lean definitions literally (Gam = closure, minGens = nonzero non-sums,
binom : Nat x Int) and compares with Koszul homology of K[S], graded by S.
beta_{d,s} = dim H_d of the strand spanned by e_F (x) t^(s-sum F), s-sum F in S."""
import sys
from math import comb
from itertools import combinations
def binom(a,b): return comb(a,b) if b>=0 else 0
def formula(m,n,d): return d*binom(m-2,d+1)-2*binom(m-3,d-1)+(n-1)*binom(m-n,d-n+2)-(n-3)*binom(m-n-1,d-n+1)
def rank(rows,p):   # rows: dicts
    piv={}
    for r in rows:
        r=dict(r)
        while r:
            k=min(r)
            if k in piv:
                q=r[k]
                for a,v in piv[k].items():
                    w=(r.get(a,0)-q*v)%p
                    if w: r[a]=w
                    else: r.pop(a,None)
            else:
                i=pow(r[k],-1,p); piv[k]={a:v*i%p for a,v in r.items()}; break
    return len(piv)
# formula vanishes for d>=m-2 and is >=0 throughout
for m in range(6,60):
    for n in range(4,m-1):
        for d in range(1,m+5):
            v=formula(m,n,d); assert v>=0 and (d<m-2 or v==0) and (d!=m-3 or v>0),(m,n,d,v)
print("formula >=0, last nonzero at d=m-3, zero for d>=m-2: ok m<60")
for m in range(6,10):
    for n in range(4,m-1):
        G=[a for a in range(m,2*m) if a not in(m+n,m+n+1)]; B=sum(G)+4*m
        S={0}
        for s in range(1,B+1):
            if any(s-a in S for a in G): S.add(s)
        assert all(s in S for s in range(2*m,B+1))            # cofinite: a numerical semigroup
        mg=[s for s in sorted(S) if s and not any(a and s-a and (s-a) in S for a in S if a<=s)]
        assert mg==G and len(mg)==m-2 and min(mg)==m and max(mg)-min(mg)==(m-1 if n<m-2 else m-3)  # n=m-2 omits 2m-2 and 2m-1 (Remark 2.3)
        for p in (2,3,5):
            b=[0]*(m+1)
            for s in S:
                L=[[F for F in combinations(G,d) if s-sum(F) in S] for d in range(m)]
                r=[0]*(m+1)
                for d in range(1,m): r[d]=rank([{F[:i]+F[i+1:]:(-1)**i%p for i in range(d)} for F in L[d]],p) if L[d] else 0
                for d in range(m): b[d]+=len(L[d])-r[d]-r[d+1]
            assert b[0]==1 and all(b[d]==formula(m,n,d) for d in range(1,m+1)),(m,n,p,b)
        print(m,n,b,"ok p=2,3,5",flush=True)
