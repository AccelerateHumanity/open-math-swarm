"""Slice-only words on the clusters of the edgeless cube.
Layers coded: inf=9, a=1, b=2, 0; T_{i,l}: rotate cells with coordinate i equal to l (right-hand rule)."""
from sympy.combinatorics import Permutation, PermutationGroup
from math import factorial
def T(i,l,c):
    if c[i]!=l: return c
    d=list(c); d[(i+1)%3]=-c[(i+2)%3]; d[(i+2)%3]=c[(i+1)%3]; return tuple(d)
def orbit(c,ls):
    S={c}; st=[c]
    while st:
        c=st.pop()
        for i in range(3):
            for l in ls:
                for s in (l,-l):
                    d=T(i,s,c)
                    if d not in S: S.add(d); st.append(d)
    return sorted(S)
def perm(i,l,cells):
    ix={c:n for n,c in enumerate(cells)}
    return Permutation([ix[T(i,l,c)] for c in cells])
C1=orbit((1,2,9),(1,2,9)); C2=orbit((2,1,9),(1,2,9)); X=orbit((1,0,9),(1,0,9)); D=orbit((1,1,9),(1,9))
print("sizes",len(C1),len(C2),len(X),len(D), "disjoint", not set(C1)&set(C2))
def normal_comm(cells,A,B):
    U=[perm(i,l,cells) for i in range(3) for l in A]; V=[perm(i,l,cells) for i in range(3) for l in B]
    G=PermutationGroup(U+V)
    K=G.normal_closure(PermutationGroup([ (u*v*u**-1*v**-1) for u in U for v in V if not (u*v*u**-1*v**-1).is_Identity]))
    return G.order(),K.order()
h=factorial(24)//2
g,k=normal_comm(C1,(1,-1),(2,-2)); print("C(a,b): G/|A24|",g/h,"K/|A24|",k/h)
g,k=normal_comm(X,(1,-1),(0,)); print("cross: ",g/h,k/h)
g,k=normal_comm(C1+C2,(1,-1),(2,-2)); print("both: ",g/h**2,k/h**2)
G=PermutationGroup([perm(i,l,D) for i in range(3) for l in (1,-1)]); print("diag slices", G.order()/h)
G=PermutationGroup([perm(i,l,D) for i in range(3) for l in (1,-1,9,-9)]); print("diag all", G.order()/h)
