"""Sanity check on finite analogues: M = G + G/L with x*s = x for x in G/L.
Verifies associativity and that the classes of ~n are the conjugacy classes of G plus G/L."""
from itertools import permutations, product

def closure(gs, mul, e):
    H = {e}; todo = [e]
    while todo:
        a = todo.pop()
        for g in gs:
            b = mul(a, g)
            if b not in H: H.add(b); todo.append(b)
    return H

def check(n, gens):
    G = list(permutations(range(n))); e = tuple(range(n))
    gm = lambda a, b: tuple(a[b[i]] for i in range(n))
    L = closure(gens, gm, e)
    coset = {g: frozenset(gm(g, l) for l in L) for g in G}
    S = G + list(set(coset.values()))
    def mul(a, b):
        if isinstance(a, frozenset): return a
        if isinstance(b, frozenset): return coset[gm(a, next(iter(b)))]
        return gm(a, b)
    for a, b, c in product(S, repeat=3):
        assert mul(mul(a, b), c) == mul(a, mul(b, c))
    def nconj(a, b):  # M is a monoid, so M^1 = M
        return any(mul(a, g) == mul(g, b) and mul(mul(g, b), h) == a and
                   mul(b, h) == mul(h, a) and mul(mul(h, a), g) == b
                   for g in S for h in S)
    inv = {g: next(h for h in G if gm(g, h) == e) for g in G}
    for a, b in product(S, repeat=2):
        pa, pb = isinstance(a, frozenset), isinstance(b, frozenset)
        want = True if pa and pb else False if pa != pb else \
            any(gm(gm(inv[g], a), g) == b for g in G)
        assert nconj(a, b) == want
    print("n =", n, "|L| =", len(L), "|M| =", len(S), "ok")

check(3, [(1, 0, 2)]); check(3, [(1, 2, 0)]); check(3, [])
check(4, [(1, 0, 2, 3), (0, 1, 3, 2)]); check(4, [(1, 2, 0, 3)])
