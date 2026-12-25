"""Value of the game exactly as defined in solution.lean (Searcher / RevealRule / Succeeds), by a
sequence-form LP: queries are ALL subsets of size <= k (empty one included), the reveal may depend on
hiding, history and query.  Compared with the paper: v_M(3,3,2)=3/5 (not accurate), (4,3,2)=2/5."""
import itertools
from math import comb
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
def value(n,d,k):
    Qs=[Q for j in range(min(k,n)+1) for Q in itertools.combinations(range(n),j)]
    cnt=[1]; ub=[]; eq=[]                      # var 0 = value; rows are dicts, <=0 or = rhs
    def new(): cnt[0]+=1; return cnt[0]-1
    ms=[tuple(c.count(b) for b in range(n)) for c in itertools.combinations_with_replacement(range(n),d)]
    def node(par,t,rem):   # par: realization variable (None = root); rem: dict id->(residual, bound var)
        if t==0:
            for r,w in rem: ub.append({w:1,par:-1} if par is not None else {w:1})
            return
        xs=[new() for _ in Qs]
        e={x:1 for x in xs}
        if par is None: eq.append((e,1))
        else: e[par]=-1; eq.append((e,0))
        tot=[{w:1} for r,w in rem]
        for Q,x in zip(Qs,xs):
            kids={b:[] for b in Q}
            for i,(r,w) in enumerate(rem):
                C=[b for b in Q if r[b]]
                if not C: continue
                v=new(); tot[i][v]=-1
                for b in C:
                    r2=list(r); r2[b]-=1; u=new(); ub.append({v:1,u:-1}); kids[b].append((tuple(r2),u))
            for b in Q:
                if kids[b]: node(x,t-1,kids[b])
        ub.extend(tot)
    node(None,d,[(m,0) for m in ms])
    def mat(rows):
        I=[];J=[];V=[]
        for i,r in enumerate(rows):
            for j,a in r.items(): I.append(i);J.append(j);V.append(a)
        return csr_matrix((V,(I,J)),shape=(len(rows),cnt[0]))
    c=np.zeros(cnt[0]); c[0]=-1
    s=linprog(c,A_ub=mat(ub),b_ub=np.zeros(len(ub)),A_eq=mat([e for e,_ in eq]),b_eq=[b for _,b in eq],bounds=(0,None),method="highs")
    return -s.fun
for n,d,k in [(1,1,0),(2,2,0),(1,3,1),(2,2,1),(3,2,1),(3,1,2),(3,1,3),(3,2,2),(4,2,2),(5,2,3),(2,2,2),(4,2,3),(3,3,2),(4,3,2)]:
    v=value(n,d,k); f=Fraction(k**d,comb(n+d-1,d))
    print((n,d,k),"LP value",round(v,6),"formula",f,round(float(f),6),"n>=d(k-1)+1:",n>=d*(k-1)+1,"equal:",abs(v-f)<1e-6,flush=True)
