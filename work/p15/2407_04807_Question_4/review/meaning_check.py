"""Literal evaluation of the Lean definitions (DPCover, IsFold, IsFull, numColorings, signedCount)
for tiny (n, m = 2l), over EVERY simple graph H on W with |W| = n*m where feasible, otherwise over all full covers."""
import itertools
def colorings(n, m, E):
    # W = range(n*m), L(v) = block v; independent transversals counted as subsets T of W
    E = set(map(frozenset, E)); c = 0
    for T in itertools.combinations(range(n*m), n):
        if all(sum(w//m == v for w in T) == 1 for v in range(n)) and \
           not any(frozenset(p) in E for p in itertools.combinations(T, 2)): c += 1
    return c
def signed(n, lam):
    K = [z for z in range(-(lam//2), lam//2+1) if lam % 2 or z != 0]
    return sum(all(f[u] != -f[v] for u in range(n) for v in range(n) if u != v)
               for f in itertools.product(K, repeat=n))
def valid(n, m, E):
    A = set(E) | {(b, a) for a, b in E}
    for a, b in A:
        if a//m == b//m: return False                       # edges axiom
    for a in range(n*m):
        for v in range(n):
            if sum((a, b) in A for b in range(v*m, v*m+m)) > 1: return False  # matching axiom
    return all(sum(1 for a, b in E if {a//m, b//m} == {u, v}) == m            # IsFull
               for u in range(n) for v in range(u))
def all_graphs(n, m):
    P = list(itertools.combinations(range(n*m), 2)); need = m*n*(n-1)//2
    for E in itertools.combinations(P, need):               # other edge numbers cannot be valid
        if valid(n, m, E): yield E
def perms(n, m):
    pr = list(itertools.combinations(range(n), 2))
    for s in itertools.product(itertools.permutations(range(m)), repeat=len(pr)):
        yield [(u*m+i, v*m+p[i]) for (u, v), p in zip(pr, s) for i in range(m)]
for n, m in [(1,2),(1,4),(2,2),(3,2),(2,4)]:
    vals = [colorings(n, m, E) for E in all_graphs(n, m)]
    print("all graphs H", n, m, "covers", len(vals), "max", max(vals), "P_SG", signed(n, m)); assert max(vals) == signed(n, m)
for n, m in [(4,2),(3,4)]:
    b = max(colorings(n, m, E) for E in perms(n, m)); print("all full covers", n, m, b, signed(n, m)); assert b == signed(n, m)
for m in (2,4,6,8,10):   # Theorem 3 and the formulas for K_2, K_3 quoted in the paper
    assert signed(2, m) == m*(m-1) and signed(3, m) == (m-1)**3+1 and signed(4, m) == m**4-6*m**3+15*m**2-13*m
print("signed counts agree with the paper's formulas for n = 2, 3, 4, m <= 10")
