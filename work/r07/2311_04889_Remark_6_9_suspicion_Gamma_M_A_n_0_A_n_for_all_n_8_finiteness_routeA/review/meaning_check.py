"""Checks of the encoding: in A_n (n=4..7) every element of T2(A_n), as in the Lean
definition (h1,h2,h3 of order 2, commuting, product 1, NOT assumed distinct), has exactly
three distinct members, so each equation has weight 3. Prints counts, and columns not covered."""
from itertools import permutations
def mul(p,q): return tuple(p[i] for i in q)
def even(p): return sum(p[i]>p[j] for i in range(len(p)) for j in range(i,len(p)))%2==0
for n in range(3,8):
    e=tuple(range(n))
    inv=[p for p in permutations(range(n)) if p!=e and mul(p,p)==e and even(p)]
    S=set(inv);T=set()
    for h in inv:
        for k in inv:
            l=mul(h,k)               # h3 = (h1h2)^-1 = h1h2 when they commute
            if mul(k,h)==l and l in S: T.add(frozenset((h,k,l)))
    cov=set().union(*T) if T else set()
    print(n,"O2",len(inv),"T2",len(T),"sizes",{len(t) for t in T},"uncovered",len(S-cov))
