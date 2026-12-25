"""Compare the Lean definitions with the wording of arXiv:2503.00189 on small cases."""
from itertools import combinations, permutations, product
def edges(n): return [(frozenset(t), h) for h in range(n) for t in combinations([v for v in range(n) if v != h], 2)]
def lean_I0(E, n):  # ContainsI0, literally
    return any((frozenset((a, b)), e) in E and (frozenset((c, d)), e) in E for a, b, c, d, e in permutations(range(n), 5))
def paper_I0(E):    # Theorem 1.8: some |e1 n e2| = 1 with common vertex not a tail-vertex of either
    for (t, h), (u, g) in product(E, E):
        c = (t | {h}) & (u | {g})
        if len(c) == 1 and not (c & t) and not (c & u): return True
    return False
def col(E, n, k): return any(all(len({f[v] for v in t | {h}}) > 1 for t, h in E) for f in product(range(k), repeat=n))
# both conditions are "some pair of hyperedges is bad", so pairs suffice; two hyperedges span at most 6 vertices
n = 6; P = edges(n); bad = cnt = 0
for i, x in enumerate(P):
    for y in P[i:]:
        cnt += 1; bad += lean_I0({x, y}, n) != paper_I0([x, y])
print("pairs on 6 vertices:", cnt, "disagreements:", bad)
I = {(frozenset(t), h) for t, h in [((1,2),3),((2,3),4),((3,4),5),((4,5),1),((1,5),2),((1,3),4),((2,4),5),((3,5),1),((1,4),2),((2,5),3)]}
I = {(frozenset(v-1 for v in t), h-1) for t, h in I}
print("paper's I: contains I0:", lean_I0(I, 5), "2-col:", col(I, 5, 2), "3-col:", col(I, 5, 3))
for n in range(5):
    E = edges(n); print("n =", n, "all edges:", len(E), "contains I0:", lean_I0(E, n), "3-col:", col(E, n, 3))
E = edges(5); print("n = 5 all edges: contains I0:", lean_I0(set(E), 5))
E = edges(7); print("n = 7 all edges: contains I0:", lean_I0(set(E), 7), "3-col:", col(E, 7, 3))
