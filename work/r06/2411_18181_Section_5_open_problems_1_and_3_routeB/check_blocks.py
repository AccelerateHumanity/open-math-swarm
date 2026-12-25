"""Finite checks for Section 4 of writeup.md (not part of the Lean proof).
A sequence of k oriented blocks is a signed permutation.  An automorphism that acts on a vertical
alpha with sign e and on beta with sign f sends (X on alpha)(Y on beta) to (X^e, Y^f) or (Y^f, X^e);
a whole sequence may also be put on one of the two verticals."""
from math import factorial
def fl(b, e): return b if e > 0 else tuple(-x for x in reversed(b))
def size(k, gens):
    s = tuple(range(1, k+1)); seen = {s}; st = [s]
    while st:
        c = st.pop()
        for g in gens:
            for n in g(c):
                if n not in seen: seen.add(n); st.append(n)
    return len(seen)
def two(e, f, swap):          # alpha < beta, order of images kept or swapped
    def g(c):
        for i in range(len(c)+1):
            X, Y = fl(c[:i], e), fl(c[i:], f)
            yield Y+X if swap else X+Y
    return g
def three(e, order):          # three verticals, same sign e
    def g(c):
        for i in range(len(c)+1):
            for j in range(i, len(c)+1):
                p = [fl(c[:i], e), fl(c[i:j], e), fl(c[j:], e)]
                yield p[order[0]]+p[order[1]]+p[order[2]]
    return g
for k in range(1, 6):
    for e, f in ((1, -1), (-1, 1)):
        for swap in (0, 1):
            assert size(k, [two(e, f, swap)]) == 2**k*factorial(k)
    assert size(k, [three(1, (2, 1, 0))]) == factorial(k)        # positive, order reversing
    assert size(k, [three(-1, (0, 1, 2))]) == (2*factorial(k))   # negative, order preserving
print("ok")
