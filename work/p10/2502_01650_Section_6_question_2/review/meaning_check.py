"""Transcribes the definitions of solution.lean for |L|=2 and tests them against the text of arXiv:2502.01650.
Layers: 0, +-1, +-2, and +-9 for +-infinity."""
from itertools import product
from sympy.combinatorics import Permutation, PermutationGroup
INF=9; LAY=[0,1,-1,2,-2,INF,-INF]; fin=[a for a in LAY if abs(a)!=INF]
rot={'x':lambda p:(p[0],-p[2],p[1]),'y':lambda p:(p[2],p[1],-p[0]),'z':lambda p:(-p[1],p[0],p[2])}
ax={'x':0,'y':1,'z':2}
cells=[p for p in product(LAY,repeat=3) if sum(abs(a)==INF for a in p)==1]
idx={c:i for i,c in enumerate(cells)}
def turn(i,a,c): return rot[i](c) if c[ax[i]]==a else c
def col(p):
    for k,(u,v) in enumerate([('r','o'),('b','g'),('w','y')]):
        if p[k]==INF: return u
        if p[k]==-INF: return v
# the paper's sample values (Section 2)
assert turn('x',1,(1,2,INF))==(1,-INF,2)
assert turn('x',1,(1,-INF,2))==(1,-2,-INF)
assert turn('x',INF,(INF,1,2))==(INF,-2,1)
assert len(cells)==6*25
for i in 'xyz':
    for a in LAY:
        im=[turn(i,a,c) for c in cells]; assert sorted(im)==sorted(cells)
        # only cells of the layer move; a slice moves at most 4 per row
        assert all(c[ax[i]]==a for c,d in zip(cells,im) if c!=d)
# SameCluster: forward reachability
seen={};cl=[]
for c in cells:
    if c in seen: continue
    S={c};st=[c]
    while st:
        d=st.pop()
        for i in 'xyz':
            for a in LAY:
                e=turn(i,a,d)
                if e not in S: S.add(e);st.append(e)
    assert not any(d in seen for d in S)
    for d in S: seen[d]=len(cl)
    cl.append(S)
print('cluster sizes',sorted(map(len,cl)))
for S in cl:
    cnt={k:sum(col(c)==k for c in S) for k in 'robgwy'}
    cen=[sum(a==0 for a in c)==2 for c in S]
    assert (all(cen) and len(S)==6) or (not any(cen) and set(cnt.values())=={4})
    rep=[c for c in S if c[2]==INF and c[0]>0 and c[1]>=0]
    assert len(rep)==(0 if all(cen) else 1)   # representative C(x,y) of the paper
# center colourings allowed by IsStandard
C=[c for c in cells if sum(a==0 for a in c)==2]
orb={tuple(col(c) for c in C)};st=[tuple(C)];S={tuple(C)}
while st:
    t=st.pop()
    for i in 'xyz':
        u=tuple(rot[i](c) for c in t)
        if u not in S: S.add(u);st.append(u)
print('center colourings',len({tuple(col(c) for c in t) for t in S}))
# even cube = cells with no 0 coordinate: invariant, and layer-0 twists fix it pointwise
E=[c for c in cells if 0 not in c]
assert all(0 not in turn(i,a,c) for c in E for i in 'xyz' for a in LAY)
assert all(turn(i,0,c)==c for c in E for i in 'xyz')
print('even subcube: invariant under all twists, fixed pointwise by layer-0 twists')
# aside in the paper / write-up: group of the slice twists on single clusters
for name,r,ls in [('C(2,1)',(2,1,INF),[1,-1,2,-2]),('C(1,1)',(1,1,INF),[1,-1]),('C(1,0)',(1,0,INF),[0,1,-1])]:
    S=sorted(cl[seen[r]]);k={c:j for j,c in enumerate(S)}
    G=PermutationGroup([Permutation([k[turn(i,a,c)] for c in S]) for i in 'xyz' for a in ls])
    print(name,'slice group order',G.order())
