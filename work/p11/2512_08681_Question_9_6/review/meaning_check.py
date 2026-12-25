# Literal evaluation of the Lean definitions (rowSet, colSet, IsTripleArray, IsQuadArray, transpose),
# including symbols of Fin v that might not occur, and an independent parameter search.
def const(vals): return len(set(vals)) <= 1
def triple(A,r,c,v):
    R=[{A[i][j] for j in range(c)} for i in range(r)]; C=[{A[i][j] for i in range(r)} for j in range(c)]
    return (all(len(x)==c for x in R) and all(len(x)==r for x in C)
        and const([sum(A[i][j]==x for i in range(r) for j in range(c)) for x in range(v)])
        and const([len(p&q) for p in R for q in C])
        and const([len(R[i]&R[s]) for i in range(r) for s in range(r) if i!=s])
        and const([len(C[j]&C[t]) for j in range(c) for t in range(c) if j!=t])), R, C
def quad(A,r,c,v):
    ok,R,C=triple(A,r,c,v)
    return ok, ok and const([len(R[i]&R[s]&K) for i in range(r) for s in range(r) if i!=s for K in C])
cols=[[5,3,4,6],[7,8,3,9],[6,7,10,1],[8,5,2,10],[11,2,7,4],[9,1,5,11],[4,12,1,8],[12,6,9,2],[10,11,12,3]]
T=[[x-1 for x in k] for k in cols]; A=[list(x) for x in zip(*T)]
print("Figure 1, 4x9 v=12 (triple,quad):",quad(A,4,9,12),"transpose:",quad(T,9,4,12))
# All (r,c,v) with r,c<=N: quad-admissible = r c=v e, (r-1)|c(e-1), (c-1)|r(e-1), (r-1)|e(e-1)
N=400; one=both=triv=0
from math import gcd
def adm(r,c,e): return c*(e-1)%(r-1)==0 and r*(e-1)%(c-1)==0 and e*(e-1)%(r-1)==0
for r in range(2,N+1):
    for c in range(2,N+1):
        for e in range(1,min(r,c)+1):
            if r*c%e or not adm(r,c,e): continue
            t=adm(c,r,e)
            if e==1 or e==min(r,c): triv+=t; assert t
            else: one+=1; both+=t
print("r,c <=",N,": non-trivial quad-admissible",one,"both orientations",both,"; trivial, both orientations",triv)
