"""Independent check of the examples in writeup.md, directly from the definitions (sets, no bit tricks)."""
from itertools import combinations as C
def S(f):
    f = list(f)
    return {frozenset(x) for r in range(len(f)+1) for x in C(sorted(f), r)}
def gen(L): return set().union(*[S(f) for f in L])
def fac(H): return {f for f in H if not any(f < g for g in H)}
def up(H, V): return H | {I | {p} for I in H for p in V - I}
def is_shelling(L, H):
    L = [frozenset(map(int, f)) for f in L]
    assert len(set(L)) == len(L) and set(L) == fac(H)
    for k in range(1, len(L)):
        if len(L[k]) >= 2:
            I = S(L[k]) & gen(L[:k])
            assert all(len(m) == len(L[k]) - 1 for m in fac(I)), (k, L[k])
    return True
def link_facets(H, Q): return sorted(''.join(map(str, sorted(f - Q))) for f in fac({X for X in H if Q <= X}))
def show(F): return ' '.join(sorted(''.join(map(str, sorted(f))) for f in F))

print("1. strip on 6 vertices")
L = ['015', '012', '023', '234']; H = gen([map(int, f) for f in L]); V = frozenset(range(6))
print(is_shelling(L, H), "| facets of up:", show(fac(up(H, V))), "| link of 45:", link_facets(up(H, V), frozenset({4, 5})))
print("2. pure family, n = 7..9")
for n in (7, 8, 9):
    L1 = L + ['02%d' % p for p in range(6, n)]; H = gen([map(int, f) for f in L1]); V = frozenset(range(n))
    print(n, is_shelling(L1, H), link_facets(up(H, V), frozenset({4, 5})))
print("3. boolean representable example on 8 vertices")
V = frozenset(range(8))
G = [frozenset(map(int, g)) for g in ['267', '026', '045', '012467', '03456']]
Fam = {V, frozenset()}
for g in G: Fam |= {g & f for f in Fam}
P = S(V)
def transversals(Fam):
    """sets with an ordering x1..xk and a chain F0<...<Fk in Fam with xi in Fi - F(i-1)"""
    res = set(); layer = {(frozenset(), F) for F in Fam}
    while layer:
        res |= {X for X, _ in layer}
        layer = {(X | {x}, F2) for X, F in layer for F2 in Fam if F < F2 for x in F2 - F}
    return res
H = transversals(Fam)
assert all(frozenset({v}) in H for v in V) and all(X - {x} in H for X in H for x in X)
flats = {F for F in P if all(I | {p} in H for I in H if I <= F for p in V - F)}
print("family:", show(Fam)); print("flats:", show(flats))
print("H = transversals of its own flats (boolean representable):", transversals(flats) == H)
L = ['01345','02345','01346','02346','01236','01456','02456','01256','03457','03467','02367','12367','23467','04567','02567','12567','24567']
print("shelling ok:", is_shelling(L, H), len(L), "facets")
U = up(H, V); print("link of 1357 in up:", link_facets(U, frozenset({1, 3, 5, 7})))
