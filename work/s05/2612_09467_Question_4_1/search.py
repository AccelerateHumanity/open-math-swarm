# For each nonsquare m and each Pell matrix E=[[u,mv],[v,u]] (u^2-mv^2=+-1, v>0),
# compute L(E) = min path length from inf to u/v of parity of det E (= d or d+1),
# and whether a non-backtracking closable path of length L(E) exists
# (equivalently a non-degenerate (1,L)-type PICF with this monodromy).
import sys
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt, floor, ceil
sys.setrecursionlimit(10000)
INF = None

@lru_cache(maxsize=None)
def dist(y):            # Farey distance from inf to y (y Fraction or None)
    if y is None: return 0
    if y.denominator == 1: return 1
    n = floor(y)
    return 1 + min(dist(1/(y-n)), dist(1/(y-n-1)))

def mob(Mt, x):
    a,b,c,d = Mt
    if x is None:
        return None if c == 0 else F(a, c)
    num = a*x + b; den = c*x + d
    return None if den == 0 else num/den

def mul(A,B):
    a,b,c,d=A; e,f,g,h=B
    return (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h)

def Mc(c): return (c,1,1,0)

def search(E, L):
    """exists c0..c_{L-1}, c1..c_{L-1}!=0, M(c0..c_{L-1}) inf = E inf, and E x1 != x_{L-1}."""
    x = mob(E, None)
    found = []
    def rec(P, y, r, cs):
        # P = M(c0..c_{j-1}); y = P^{-1} x local target; r remaining steps
        if r == 0:
            if y is None:
                x1 = F(cs[0]); xl1 = mob(P, F(0))
                if mob(E, x1) != xl1:
                    found.append(tuple(cs)); return True
            return False
        if dist(y) > r: return False
        if y is None:
            return False  # would need loop of length>=3; slack<=2 assumed (checked by caller)
        lo = floor(y) - r - 2; hi = ceil(y) + r + 2
        for c in range(lo, hi+1):
            if c == 0 and len(cs) >= 1: continue
            if rec(mul(P, Mc(c)), (None if y == c else 1/(y-c)), r-1, cs+[c]): return True
        return False
    rec((1,0,0,1), x, L, [])
    return found

def fund(m):
    # fundamental solution of x^2-my^2=+-1 via CF of sqrt m
    a0 = isqrt(m); mm, d, a = 0, 1, a0
    p0, p1 = 1, a0; q0, q1 = 0, 1
    while p1*p1 - m*q1*q1 not in (1, -1):
        mm = d*a - mm; d = (m - mm*mm)//d; a = (a0+mm)//d
        p0, p1 = p1, a*p1+p0; q0, q1 = q1, a*q1+q0
    return p1, q1

def run(M, Lmax):
    bad = []
    for m in range(2, M+1):
        if isqrt(m)**2 == m: continue
        u1, v1 = fund(m); n1 = u1*u1 - m*v1*v1
        # list powers k with L <= Lmax
        res = {}
        u, v = u1, v1
        for k in range(1, 40):
            sgn = n1**k
            E = (u, m*v, v, u)
            d = dist(F(u, v))
            par = 0 if sgn == 1 else 1
            Lk = d if d % 2 == par else d+1
            if d > Lmax + 2: break
            if Lk <= Lmax:
                ok = bool(search(E, Lk))
                res.setdefault(par, []).append((k, d, Lk, ok))
            u, v = u*u1 + m*v*v1, u*v1 + v*u1
        for par, lst in res.items():
            Lmin = min(t[2] for t in lst)
            if not any(t[3] and t[2] == Lmin for t in lst):
                bad.append((m, par, lst))
                print("BAD", m, par, lst, flush=True)
    return bad

if __name__ == "__main__":
    M = int(sys.argv[1]); Lmax = int(sys.argv[2])
    b = run(M, Lmax)
    print("done", M, Lmax, "bad count", len(b))
