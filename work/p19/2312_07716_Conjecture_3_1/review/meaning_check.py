"""Literal transcription of the Lean definitions (IsZigZag, Contains at size n, reverse, complement, inverse,
complementLabels, reverseRelations), n <= 6. Counts zig-zags (both orientations / first / second), symmetry orbits of
their classes (computed on bases = permutations of size n containing P), and counterexamples to the conclusion."""
from itertools import permutations
def zz(n,l,e): return frozenset((l[i],l[j]) for i in range(n) for j in range(n) if i%2==e and abs(i-j)==1)
for n in range(0,7):
    S=list(permutations(range(n)))
    Z0={zz(n,l,0) for l in S}; Z1={zz(n,l,1) for l in S}; Z=Z0|Z1
    B={P:frozenset(s for s in S if all(s[a]<s[b] for a,b in P)) for P in Z}
    byB={b:P for P,b in B.items()}; assert len(byB)==len(Z)
    rev=lambda b:frozenset(s[::-1] for s in b)
    com=lambda b:frozenset(tuple(n-1-x for x in s) for s in b)
    def inv(b):
        o=set()
        for s in b:
            v=[0]*n
            for i,x in enumerate(s): v[x]=i
            o.add(tuple(v))
        return frozenset(o)
    seen=set(); orbs=0; bad=0; revlab=0
    cl=lambda P:frozenset((n-1-a,n-1-b) for a,b in P); rr=lambda P:frozenset((b,a) for a,b in P)
    orb1=set()
    for P in Z:
        assert rev(B[P])==B[cl(P)] and com(B[P])==B[rr(P)]   # the two facts quoted from Gao-Kitaev
        O={B[P]}; todo=[B[P]]
        while todo:
            b=todo.pop()
            for c in (rev(b),com(b),inv(b)):
                if c not in O: O.add(c); todo.append(c)
        hit={byB[b] for b in O if b in byB}
        bad+=len(hit-{P,cl(P),rr(P),cl(rr(P))})
        orb1.add(frozenset(hit))
    print("n",n,"one orientation",len(Z0),len(Z1),"both",len(Z),"symmetry classes: both orientations",len(orb1),
      "first only",len({o&Z0 for o in orb1}-{frozenset()}),"counterexamples",bad,flush=True)
