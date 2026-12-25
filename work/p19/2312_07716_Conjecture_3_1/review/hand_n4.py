"""n=3,4: list the zig-zags P, Q (1-based relations a<b) with B(Q)=B(P)^{-1}; compare with the hand argument of the review."""
from itertools import permutations
def poset(l, up):
    return frozenset((l[i], l[i+1]) if (i % 2 == 0) == up else (l[i+1], l[i]) for i in range(len(l)-1))
for n in (3, 4):
    S = list(permutations(range(1, n+1)))
    Z = {poset(l, u) for l in S for u in (True, False)}
    B = {r: frozenset(s for s in S if all(s[a-1] < s[b-1] for a, b in r)) for r in Z}
    for r in sorted(Z, key=sorted):
        I = frozenset(tuple(s.index(v)+1 for v in range(1, n+1)) for s in B[r])
        for q in Z:
            if B[q] == I: print(n, "P", sorted(r), "Q", sorted(q))
