"""Self-contained check of the 6-vertex counterexample (no dependencies)."""
from itertools import combinations, product
V=range(6); E=[{1,2,3},{0,2,4},{0,3,4},{0,1,5}]; full=set(V)
def spread(F): return F|{v for e in E for v in e if e-{v}<=F}
def run(S):
    F=set()
    for x in S:
        if x in F: return None          # not a valid sequence
        F=spread(F)|{x}
    return F
def lazy(L):
    F=set(L)
    while spread(F)!=F: F=spread(F)
    return F==full
assert run((1,5,2,3))==full
assert not any(run(T)==full for r in range(4) for T in product(V,repeat=r))
mins=[set(c) for c in combinations(V,2) if lazy(c)]
assert mins and not any(lazy(c) for c in combinations(V,1))
assert not any(m<={1,2,3,5} for m in mins)
print("b = 4, b_L = 2, minimum lazy burning sets:",mins)
print("smallest lazy subsets of {1,2,3,5}:",[c for c in combinations((1,2,3,5),3) if lazy(c)])
