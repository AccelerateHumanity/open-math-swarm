"""Checks for the folding comparison Z -> N.
1. f(x)=2x (x>=0), f(x)=-2x-1 (x<0) maps [-n,n) onto [0,2n) and |f(x)-f(y)| <= 2|x-y|.
2. Exact enumeration on 4 vertices: the FK(q) measure on [0,4) at parameter 2^a*beta
   gives every pair-connection probability at least that of [-2,2) at beta (vertices matched by f)."""
import itertools, math
f = lambda x: 2*x if x >= 0 else -2*x-1
n = 400
assert sorted(map(f, range(-n, n))) == list(range(2*n))
assert all(abs(f(x)-f(y)) <= 2*abs(x-y) for x in range(-n, n) for y in range(-n, n))
def fk(V, w, q):
    E = list(itertools.combinations(V, 2)); Z = 0; C = dict.fromkeys(E, 0.0)
    for s in itertools.product((0, 1), repeat=len(E)):
        p = {v: v for v in V}
        def r(v):
            while p[v] != v: v = p[v]
            return v
        W = 1.0
        for e, o in zip(E, s):
            if o: W *= w(*e); p[r(e[0])] = r(e[1])
        W *= q**len({r(v) for v in V}); Z += W
        for e in E:
            if r(e[0]) == r(e[1]): C[e] += W
    return {e: c/Z for e, c in C.items()}
mn = 9
for a in (1.2, 1.5, 2.0):
    for b in (0.1, 0.5, 1.0, 2.0):
        for q in (1, 2, 3):
            z = fk(range(-2, 2), lambda x, y: math.expm1(b*abs(x-y)**-a), q)
            h = fk(range(4), lambda x, y: math.expm1(2**a*b*abs(x-y)**-a), q)
            for (x, y), c in z.items():
                d = h[tuple(sorted((f(x), f(y))))] - c; mn = min(mn, d); assert d > -1e-12
print("all checks passed; smallest difference", mn)
