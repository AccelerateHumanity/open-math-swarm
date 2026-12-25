"""Independent recomputation of the counterexample invariants from the definitions, by matrix products.
Submonoid S of M with one hole; irreducibles found by testing every splitting x = y z (z = y^-1 x, exact integers)."""
from itertools import product
import sympy as sp

def mul(x, y):
    n = len(x)
    return tuple(tuple(sum(x[i][k]*y[k][j] for k in range(n)) for j in range(n)) for i in range(n))
def one(n): return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))
def inv(x):                       # inverse of a unitriangular matrix, by the finite Neumann series
    n = len(x); I = one(n); N = tuple(tuple(I[i][j]-x[i][j] for j in range(n)) for i in range(n))
    r = I; p = I
    for _ in range(n):
        p = mul(p, N); r = tuple(tuple(r[i][j]+p[i][j] for j in range(n)) for i in range(n))
    assert mul(r, x) == I
    return r
top = lambda x: max(map(max, x))

def invariants(elts, inM, hole):
    """elts: all elements of M needed (all a <= 12 for A; a box of parameters for B, where only the irreducibles are used); one hole."""
    I = one(len(hole)); S = [x for x in elts if x != hole]
    r = next(k for k in range(1, top(hole)+2) if not any(x == hole and k <= top(x) for x in elts))
    n = len({I} | {x for x in S if not (top(x) >= r or x == I)})
    nat = lambda z: all(v >= 0 for row in z for v in row)
    irr = []
    for x in S:
        if x == I: continue
        dec = False
        for y in S:
            if y == I or y == x or any(a > b for r1, r2 in zip(y, x) for a, b in zip(r1, r2)): continue
            z = mul(inv(y), x)
            if nat(z) and inM(z) and z not in (I, hole): dec = True; break
        if not dec: irr.append(x)
    return r, n, irr

def A(a, m): return ((1, a, m*a), (0, 1, 0), (0, 0, 1))
def B(p, q, c, a, m):
    X = [list(r) for r in one(6)]
    X[0][1], X[1][2], X[0][2], X[3][4], X[3][5] = p, q, c, a, m*a
    return tuple(map(tuple, X))

# G is a group, given by x_23 = 0, x_13 = m x_12 in the unitriangular matrices, of dimension 1
a, b, m = sp.symbols('a b m')
MA = lambda t: sp.Matrix([[1, t, m*t], [0, 1, 0], [0, 0, 1]])
assert (MA(a)*MA(b)-MA(a+b)).applyfunc(sp.expand) == sp.zeros(3)
for m in range(1, 13):
    E = [A(t, m) for t in range(13)]
    r, n, irr = invariants(E, lambda z: z[1][2] == 0 and z[0][2] == m*z[0][1], A(1, m))
    e = len(irr); assert [x[0][1] for x in irr] == [2, 3]
    print(f"A m={m}: r={r} n={n} e={e}; {r} <= {e*n} is {r <= e*n}")
for m in range(1, 6):
    E = [B(p, q, c, t, m) for p, q, c, t in product(range(3), range(3), range(3), range(5))]
    inB = lambda z: z[3][5] == m*z[3][4] and all(z[i][j] == 0 for i in range(3) for j in range(3, 6)) and z[4][5] == 0
    irr = invariants(E, inB, B(0, 0, 0, 1, m))[2]
    r = m+1
    n = sum(1 for p, q, c, t in product(range(r), repeat=4) if top(B(p, q, c, t, m)) < r and (p, q, c, t) != (0, 0, 0, 1))
    e = len(irr)
    print(f"B m={m}: r={r} n={n} e={e}; {4*r**4} <= {e*n} is {4*r**4 <= e*n}")
