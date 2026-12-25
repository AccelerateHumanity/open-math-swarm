"""Exact checks for the write-up (sympy).
1. normal-form arithmetic in CSD_n(K): z central, phi respects the relations,
   and phi composed with the two representations agree.
2. the three-variable Keller map used for n >= 6: determinant and a collision.
"""
from fractions import Fraction
from itertools import combinations
import random
import sympy as sp

class CSD:
    """Elements: dict {sorted index tuple: coefficient}; rewrite x_j x_i -> x_i x_j + d_ij, i<j."""
    def __init__(s, n, d): s.n, s.d, s.memo = n, d, {}
    def word(s, w):
        if w in s.memo: return s.memo[w]
        for p in range(len(w)-1):
            j, i = w[p], w[p+1]
            if j > i:
                r = dict(s.word(w[:p]+(i, j)+w[p+2:]))
                for k, c in s.word(w[:p]+w[p+2:]).items():
                    r[k] = r.get(k, 0)+c*s.d[i, j]
                r = {k: c for k, c in r.items() if c}
                break
        else: r = {w: Fraction(1)}
        s.memo[w] = r
        return r
    def mul(s, a, b):
        r = {}
        for u, c in a.items():
            for v, e in b.items():
                for k, f in s.word(u+v).items(): r[k] = r.get(k, 0)+c*e*f
        return {k: c for k, c in r.items() if c}
def add(a, b, t=1):
    r = dict(a)
    for k, c in b.items(): r[k] = r.get(k, 0)+t*c
    return {k: c for k, c in r.items() if c}

def check(n, d, c):
    """c: a nonzero vector in the kernel of the skew form."""
    A = CSD(n, d)
    x = [{(i,): Fraction(1)} for i in range(n)]
    z = {(i,): Fraction(c[i]) for i in range(n) if c[i]}
    assert all(A.mul(z, x[k]) == A.mul(x[k], z) for k in range(n))
    i0 = next(i for i in range(n) if c[i])
    y = list(x); y[i0] = add(x[i0], A.mul(z, z), Fraction(1)/c[i0])
    for i, j in combinations(range(n), 2):
        assert add(A.mul(y[j], y[i]), A.mul(y[i], y[j]), -1) == {(): d[i, j]}
    phi_z = {}
    for i in range(n): phi_z = add(phi_z, y[i], Fraction(c[i]))
    assert phi_z == add(z, A.mul(z, z))

for n in range(3, 9):
    check(n, {(i, j): Fraction(j-i) for i, j in combinations(range(n), 2)}, [1, -2, 1]+[0]*(n-3))
random.seed(1); done = 0
while done < 20:                      # random singular forms with nonzero entries, n = 4
    d = {p: Fraction(random.choice([-3, -2, -1, 1, 2, 3])) for p in combinations(range(4), 2)}
    M = sp.zeros(4)
    for (i, j), v in d.items(): M[i, j], M[j, i] = int(v), -int(v)
    ker = M.nullspace()
    if ker:
        check(4, d, [Fraction(int(v.p), int(v.q)) for v in ker[0]]); done += 1
print("part 1 ok")

X, Y, Z = sp.symbols("x y z")
F = sp.Matrix([(1+X*Y)**3*Z + Y**2*(1+X*Y)*(4+3*X*Y),
               Y + 3*X*(1+X*Y)**2*Z + 3*X*Y**2*(4+3*X*Y),
               2*X - 3*X**2*Y - X**3*Z])
print("det J =", sp.expand(F.jacobian([X, Y, Z]).det()))
target = F.subs({X: 0, Y: 0, Z: sp.Rational(-1, 4)})
sols = sp.solve([sp.expand(a-b) for a, b in zip(F, target)], [X, Y, Z], dict=True)
print("fibre over", list(target), ":", sols)
assert len(sols) > 1
for s in sols: assert sp.simplify(F.subs(s)-target) == sp.zeros(3, 1)
