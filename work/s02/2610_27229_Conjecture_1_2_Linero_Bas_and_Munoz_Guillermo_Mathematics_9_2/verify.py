"""Exact check of the finite facts used in the counterexample (rational arithmetic)."""
from fractions import Fraction as Q
from itertools import product
c, d = Q(9, 32), Q(13, 32)
def cyl(a):
    """Intervals containing x(a...) and x(complement of a...) for a prefix a."""
    x = y = (Q(0), Q(1))
    g = lambda s, i: (1 - i[1]/2, 1 - i[0]/2) if s else (i[0]/2, i[1]/2)
    for s in reversed(a):
        x = g(s, x); y = g(1 - s, y)
    return x, y
T = lambda t: min(2*t, 2 - 2*t)
def Tint(i):
    return (min(T(i[0]), T(i[1])), Q(1) if i[0] <= Q(1, 2) <= i[1] else max(T(i[0]), T(i[1])))
inU = lambda b: b[0][1] < c and b[1][1] < d
inV = lambda b: b[0][0] > c or b[1][0] > d
for n in (3, 4, 5, 8):
    A = [cyl(a) for a in product((0, 1), repeat=n)]
    B = [(Tint(y), x) for x, y in A]
    print("n =", n, "every box in U or V:", all(inU(b) or inV(b) for b in A + B),
          "| boxes of A, B in U:", sum(map(inU, A)), sum(map(inU, B)))
F = lambda p: (T(p[1]), p[0])
print("F(0,2/3) =", *F((Q(0), Q(2, 3))), "| F(1/3,1) =", *F((Q(1, 3), Q(1))))
