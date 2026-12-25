"""Checks for Question 7.6 of arXiv:2609.13361.
1. U_{1,6} with the circuit system of Example 6.8, straight from the definitions.
2. The family U_{1,g+1}, g = 5..10.
3. All sets of g circuits (g <= 4) in connected binary matroids of corank g: no collision.
   A cycle system's members are linearly independent over F_2 and span the circuit space, so
   (M, C) is encoded by which nonzero incidence vectors in F_2^g occur among the elements.
   Repeated vectors do not change dependence of C_S or a collision, but can change which
   members are circuits and connectedness only through supports, so sets of vectors suffice."""
from itertools import combinations as cb
def uu(C,S):
    return frozenset(x for x in set().union(*C) if sum(x in C[i] for i in S)==1)
def subsets(g): return [S for r in range(g+1) for S in cb(range(g),r)]
def tree(C,n):
    assert all(len(c)==2 for c in C) and len(C)==n-1
    im={}
    for S in subsets(len(C)):
        U=uu(C,S); assert not S or len(U)>=2       # dependent in U_{1,n}
        im.setdefault(U,[]).append(S)
    return [(sorted(k),v) for k,v in im.items() if len(v)>1]
C=[{1,2},{1,3},{1,4},{2,5},{2,6}]
print("U_{1,6}:",tree(C,6))
for g in range(5,11):
    print("g",g,"collisions",len(tree(C+[{2,k} for k in range(7,g+2)],g+1)))
def small(g):
    N=1<<g; pc=[bin(i).count("1") for i in range(N)]
    D=[sum(1<<e for e in range(1,N) if pc[e&S]&1) for S in range(N)]
    O=[sum(1<<e for e in range(1,N) if pc[e&S]==1) for S in range(N)]
    systems=conn=coll=0
    for E in range(0,1<<N,2):
        d=[x&E for x in D[1:]]
        if 0 in d: continue
        o=[x&E for x in O[1:]]
        if not all(any(t&~u==0 for t in d) for u in o): continue
        mins=[t for t in d if not any(s!=t and s&~t==0 for s in d)]
        if not all(d[(1<<i)-1] in mins for i in range(g)): continue
        systems+=1; comp=mins[0]; go=True
        while go:
            go=False
            for m in mins:
                if m&comp and m&~comp: comp|=m; go=True
        if comp!=E: continue
        conn+=1; coll+=len(set(o))<len(o)
    print("corank",g,"circuit systems",systems,"connected",conn,"with a collision",coll)
for g in (1,2,3,4): small(g)
