# Exact check of the counterexamples: simplex conv(0,e_1..e_n) with corners cut.
# min vol of a circumscribed parallelotope = 1/max|det| over vertices of {u : width_C(u) <= 1}.
# These vertices are computed from scratch (no use of the lemma in the write-up).
from fractions import Fraction as F
import itertools, sys
from math import factorial
def det(M):
    M=[list(r) for r in M]; n=len(M); d=F(1)
    for c in range(n):
        p=next((r for r in range(c,n) if M[r][c]!=0),None)
        if p is None: return F(0)
        if p!=c: M[c],M[p]=M[p],M[c]; d=-d
        d*=M[c][c]
        for r in range(c+1,n):
            f=M[r][c]/M[c][c]
            if f: M[r]=[a-f*b for a,b in zip(M[r],M[c])]
    return d
def solve(R):  # R u = (1,..,1)
    n=len(R); M=[list(r)+[F(1)] for r in R]
    for c in range(n):
        p=next((r for r in range(c,n) if M[r][c]!=0),None)
        if p is None: return None
        M[c],M[p]=M[p],M[c]; x=M[c][c]; M[c]=[a/x for a in M[c]]
        for r in range(n):
            if r!=c and M[r][c]!=0:
                f=M[r][c]; M[r]=[a-f*b for a,b in zip(M[r],M[c])]
    return tuple(M[r][n] for r in range(n))
def body(n,cuts):
    """cuts: dict vertex -> l ; vertex v is replaced by the points l*w+(1-l)*v, w other vertices"""
    V=[tuple(F(int(i==j)) for i in range(n)) for j in range(-1,n)]
    P=[]
    for k,v in enumerate(V):
        if k in cuts:
            l=cuts[k]; P+=[tuple(l*a+(1-l)*b for a,b in zip(w,v)) for w in V if w!=v]
        else: P.append(v)
    return P, F(1-sum(l**n for l in cuts.values()))/factorial(n)
def run(n,cuts):
    P,vol=body(n,cuts)
    D=sorted({tuple(a-b for a,b in zip(p,q)) for p in P for q in P if p!=q})
    # keep irredundant-looking directions only (longest in each direction)
    best={}
    for d in D:
        k=next(x for x in d if x!=0); key=tuple(x/abs(k) for x in d)
        if key not in best or abs(k)>best[key][0]: best[key]=(abs(k),d)
    D=[d for _,d in best.values()]
    U=set()
    for T in itertools.combinations(D,n):
        u=solve(T)
        if u and all(sum(a*b for a,b in zip(u,d))<=1 for d in D): U.add(max(u,tuple(-x for x in u)))
    m=max(abs(det(T)) for T in itertools.combinations(sorted(U),n))
    print("n",n,"cuts",{k:str(v) for k,v in cuts.items()},"vertices/2",len(U),"max det",m,"vol",vol,"min vol P/vol C =",1/(m*vol),float(1/(m*vol)),flush=True)
h=F(1,2); t=F(1,3)
run(3,{}); run(3,{0:h}); run(3,{0:h+F(1,50)}); run(3,{0:h-F(1,50)})
run(3,{0:F(1,4),1:F(1,4)})
if len(sys.argv)>1:
    run(4,{}); run(4,{0:t}); run(4,{0:t,1:t})
