"""Finite check behind the general counterexample (r >= 4, 1 <= k <= r-3).
H = two disjoint complete r-graphs on r+1 vertices plus an edge e split (r-1 | 1).
For every A subset V(H) such that at most one edge has k <= |edge & A| <= r-1:
the intersection size j of that edge is not r-2, and j = r-1 forces |V(H) - A| >= 2.
Also checks the seven-edge 4-graph H0 of solution.lean (k = 1)."""
from itertools import combinations as C
def test(n, E, r, k):
    E = [sum(1 << i for i in e) for e in E]; full = (1 << n) - 1; js = set()
    for A in range(1 << n):
        cr = [j for j in (bin(e & A).count("1") for e in E) if k <= j <= r - 1]
        if len(cr) == 1: js.add((cr[0], n - bin(A).count("1")))
    ok = all(j != r - 2 and not (j == r - 1 and b < 2) for j, b in js)
    return ok, sorted({j for j, _ in js})
print("H0", test(10, [(0,1,3,4),(0,2,3,4),(1,2,3,4),(0,1,2,5),(5,6,8,9),(5,7,8,9),(6,7,8,9)], 4, 1))
for r in range(3, 8):
    m = r + 1
    E = list(C(range(m), r)) + list(C(range(m, 2*m), r)) + [tuple(range(r-1)) + (m,)]
    for k in range(1, r):
        print("r,k =", r, k, "claimed" if k <= r-3 else "not claimed", test(2*m, E, r, k))
