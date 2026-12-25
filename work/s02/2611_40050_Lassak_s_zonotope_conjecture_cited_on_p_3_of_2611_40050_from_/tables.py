"""Tables used in the Lean file: the 16 spanning trees of K4, their potentials for a generic cost, the 7 cycles.
Also a brute-force check of the combinatorial covering lemma and of the constant."""
import itertools, sympy as sp
v=[(1,0,0),(0,1,0),(0,0,1),(1,-1,0),(1,0,-1),(0,1,-1)]
def dot(a,b): return sum(x*y for x,y in zip(a,b))
cyc=[]
for k in itertools.product((-1,0,1),repeat=6):
    if any(k) and all(sum(k[e]*v[e][i] for e in range(6))==0 for i in range(3)): cyc.append(k)
print(len(cyc),"signed cycles")   # 14
best=None
for c in itertools.product(range(0,5),repeat=6):
    if all(dot(c,k)!=0 for k in cyc):
        if best is None or sum(c)<sum(best): best=c
c=best; print("c",c)
K=[k for k in cyc if dot(c,k)>0]; print("cycles",K)
trees=[];pots=[]
for B in itertools.combinations(range(6),3):
    M=sp.Matrix([v[b] for b in B])
    if M.det()==0: continue
    assert abs(M.det())==1
    trees.append(B); pots.append(tuple(int(x) for x in M.LUsolve(sp.Matrix([c[b] for b in B]))))
print("trees",trees);print("pots",pots); assert len(trees)==16
sg=[[c[e]-dot(p,v[e]) for e in range(6)] for p in pots]
for s in itertools.product(range(3),repeat=6):
    if all(any((k[e]==1 and s[e]==2) or (k[e]==-1 and s[e]==0) for e in range(6)) for k in K):
        assert any(all(e in B or s[e]==(2 if r[e]>0 else 0) for e in range(6)) for B,r in zip(trees,sg)),s
print("covering lemma ok; ratio at the uniform point:", sp.Rational(16,6**3)/sp.Rational(1,6))
