# Independent recheck of the facts used in the proof (review part PROOF). Exact arithmetic except the sampling at the end.
import random
from fractions import Fraction as F
from itertools import combinations
from sympy import symbols, Poly, expand
# 1. counting lemma, exhaustively over all subsets of {0..10} and all shifts; also record the maximum
mx={}
for t in range(1,12):
    for S in combinations(range(11),t):
        T=set(S); cnt={}
        for a in S:
            for b in S:
                for c in S: cnt[a+b-c]=cnt.get(a+b-c,0)+1
        mx[t]=max(mx.get(t,0),max(cnt.values()))
assert all(4*v<=3*t*t+1 for t,v in mx.items())
print("lemma: exhaustive ok; max count vs floor((3t^2+1)/4):",[(t,v,(3*t*t+1)//4) for t,v in mx.items()])
# 2. final arithmetic of the Lean proof, m=100,s=1: all coefficients of the difference are nonnegative
q=symbols('q'); t=97*q+3
D=Poly(expand(16*t*(t-1)*(t-2)-5*98*q*(3*t**2+1)),q); print("arith difference:",D.all_coeffs())
assert all(c>=0 for c in D.all_coeffs())
print("union bound m=100:",F(2*5+98*4,490),float(F(402,490)))
# 3. general theorem: M=m-2s>=18s, bound in s by monotonicity; check on a grid with exact fractions
worst=0
for s in range(1,8):
    for m in range(20*s,20*s+60):
        for Q in range(3,40):
            M=m-2*s; T=(M-1)*Q+3
            b=F(2*s*Q,M*Q+1)+F(M*Q*(3*T*T+1),4*T*(T-1)*(T-2))
            if b>worst: worst=b; arg=(s,m,Q)
print("general bound, max on grid:",float(worst),"at (s,m,q)=",arg); assert worst<1
# 4. explicit witnesses: build a labelling of mG from the definition, recompute everything from scratch
def graph(name):
    K=lambda n:[(i,j) for i in range(n) for j in range(i)]
    return {"K3":(3,K(3)),"C4":(4,[(0,1),(1,2),(2,3),(3,0)]),"C7":(7,[(i,(i+1)%7) for i in range(7)]),"K5":(5,K(5)),
     "bowtie":(5,[(0,1),(1,2),(2,0),(0,3),(3,4),(4,0)]),"K2,6":(8,[(i,j) for i in range(2) for j in range(2,8)]),
     "K12":(12,K(12)),"theta":(5,[(0,2),(2,1),(0,3),(3,1),(0,4),(4,1),(0,1)])}[name]
random.seed(7)
for name in ["K3","C4","C7","K5","bowtie","K2,6","K12","theta"]:
    n,E=graph(name)
    for m,s in [(100,1),(20,1),(40,2),(60,3),(100,5)]:
        for v in (0,n-1):
            star=[j for j,e in enumerate(E) if v in e]; d=len(star); fix={}
            for i in range(s):
                c=i*(3*d-2)
                for k,j in enumerate(star):
                    fix[2*i,j]=c+(2*k+1 if k<d-1 else 3*d-2); fix[2*i+1,j]=c+(2*k+2 if k<d-1 else 2*d-1)
            N=m*len(E); used=set(fix.values()); assert len(used)==2*d*s and max(used)<=N
            pos=[(c,j) for c in range(m) for j in range(len(E)) if (c,j) not in fix]; rest=[x for x in range(1,N+1) if x not in used]
            for tr in range(1,2000):
                random.shuffle(rest); f={**fix,**dict(zip(pos,rest))}
                S={(c,x):0 for c in range(m) for x in range(n)}
                for (c,j),l in f.items():
                    for x in E[j]: S[c,x]+=l
                if all(S[c,a]!=S[c,b] for c in range(m) for a,b in E): break
            else: raise SystemExit("no witness "+name)
            assert sorted(f.values())==list(range(1,N+1)) and len(set(S.values()))<=m*n-s
    print(name,"witnesses found; last: m,s,tries,distinct sums,mn =",m,s,tr,len(set(S.values())),m*n)
