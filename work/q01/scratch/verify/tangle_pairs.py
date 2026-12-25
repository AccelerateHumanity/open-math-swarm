# own check of the four listed size-6 pairs: brute force over all label permutations, cluster sets as in the Lean definition
from itertools import permutations
P=[((((((0,4),(1,5)),2),3),(((0,3),1),((2,4),5))),((((0,4),(1,5)),2),3),(((0,3),1),((2,5),4))),
]
P=[(((((( 0,4),(1,5)),2),3),(((0,3),1),((2,4),5))),((((( 0,4),(1,5)),2),3),(((0,3),1),((2,5),4)))),
(((((0,1),3),((2,4),5)),((((0,4),(3,5)),1),2)),((((0,1),3),((2,5),4)),((((0,4),(3,5)),1),2))),
((((( 0,3),(1,4)),(2,5)),(((0,5),1),((2,3),4))),((((0,3),(1,4)),(2,5)),((0,(1,5)),((2,3),4)))),
((((( 0,3),1),((2,4),5)),(((0,4),(1,5)),(2,3))),((((0,3),1),((2,5),4)),(((0,4),(1,5)),(2,3))))]
def cl(t,out):
    s=frozenset([t]) if isinstance(t,int) else cl(t[0],out)|cl(t[1],out)
    out.add(s); return s
def C(t): o=set(); cl(t,o); return frozenset(o)
def D(c,x): return frozenset(s-{x} for s in c if s-{x})
def cat(t): return isinstance(t,int) or (isinstance(t[0],int) and cat(t[1])) or (isinstance(t[1],int) and cat(t[0]))
S=list(permutations(range(6)))
def mp(c,p): return frozenset(frozenset(p[i] for i in s) for s in c)
def canon(L,R,gone=None):
    b=None
    for p in S:
        if gone is not None and p[gone]!=5: continue
        k=tuple(sorted(tuple(sorted(s)) for s in mp(L,p))),tuple(sorted(tuple(sorted(s)) for s in mp(R,p)))
        if b is None or k<b: b=k
    return b
for T,U in P:
    r=[]
    for X in (T,U):
        L,R=C(X[0]),C(X[1])
        assert len(L)==len(R)==11
        r.append((canon(L,R),sorted(canon(D(L,x),D(R,x),x) for x in range(6))))
    print('isomorphic',r[0][0]==r[1][0],'same multideck',r[0][1]==r[1][1],'caterpillar side',any(cat(t) for X in (T,U) for t in X))
