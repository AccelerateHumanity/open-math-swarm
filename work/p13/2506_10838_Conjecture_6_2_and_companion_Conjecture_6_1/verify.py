# Verification of the explicit families used in writeup.md
import random
from fractions import Fraction
from math import gcd
import sympy as sp
x = sp.symbols('x')

def bezout(f, g):
    """unique p,q in Q[x], deg p<n, deg q<m, pf+qg=1; returns (p,q,B)."""
    F = sp.Poly(f, x); G = sp.Poly(g, x)
    m, n = F.degree(), G.degree()
    ps = sp.symbols('p0:%d' % n); qs = sp.symbols('q0:%d' % m)
    p = sum(ps[i]*x**i for i in range(n)); q = sum(qs[i]*x**i for i in range(m))
    eqs = sp.Poly(sp.expand(p*f + q*g - 1), x).all_coeffs()
    sol = sp.solve(eqs, ps + qs, dict=True)[0]
    P = sp.expand(p.subs(sol)); Q = sp.expand(q.subs(sol))
    dens = [sp.fraction(sp.Rational(c))[1] for c in sp.Poly(P, x).all_coeffs() + sp.Poly(Q, x).all_coeffs()]
    B = sp.ilcm(*dens) if dens else 1
    assert sp.expand(P*f + Q*g) == 1
    return P, Q, int(B)

def v2(a):
    a = abs(int(a)); k = 0
    while a % 2 == 0: a //= 2; k += 1
    return k

def lc(h): return sp.Poly(h, x).LC()

ok = True
for m in range(1, 7):
    for n in range(1, 7):
        # (a) d even, B = 3
        if m <= n: f, g = 2*x**m, 2*x**n + 3
        else: f, g = 2*x**m + 3, 2*x**n
        P, Q, B = bezout(f, g)
        R = abs(sp.resultant(f, g, x))
        ok &= (B == 3 and R == 2**min(m, n) * 3**max(m, n) if False else B == 3)
        ok &= (R == (2**n*3**m if m <= n else 2**m*3**n))
        # (b) B = 2, r = 1
        if m <= n: f, g = 4*x**m, 2*x**n + 1
        else: f, g = 2*x**m + 1, 4*x**n
        P, Q, B = bezout(f, g)
        R = abs(sp.resultant(f, g, x))
        ok &= (B == 2) and (R == 4**max(m, n))
        if m <= n:
            ok &= sp.expand((g - 1)**2 - x**(2*n - m)*f) == 0
        else:
            ok &= sp.expand((f - 1)**2 - x**(2*m - n)*g) == 0
        # (c) Conjecture 6.1 family (needs max(m,n) >= 2): d odd, v2(r) <= 1 < v2(R)
        if max(m, n) >= 2:
            if n >= 2: f, g, k = 2*(x**m + 1), x**n + 2, n
            else: f, g, k = x**m + 2, 2*(x**n + 1), m
            R = sp.resultant(f, g, x)
            ok &= (v2(R) == k and R != 0)
            # certificate: integers P,Q and odd D with P f + Q g = 2 D
            u = f/2 if n >= 2 else g/2; w = g if n >= 2 else f
            h = sp.invert(sp.expand(u), w, x)   # rational inverse of u mod w
            num = sp.expand(2*h*u - 2)
            Qr, rem = sp.div(num, w, x); assert rem == 0
            den = sp.ilcm(*[sp.fraction(sp.Rational(c))[1] for c in sp.Poly(h, x).all_coeffs() + sp.Poly(Qr, x).all_coeffs()])
            ok &= (den % 2 == 1)
            Pint = sp.expand(den*h) if n >= 2 else None
            # den*h*f - den*Qr*w = 2*den   (f = 2u)
            ok &= sp.expand(den*h*2*u - den*Qr*w - 2*den) == 0
print("explicit families OK:", ok)

# (d) local constancy spot check: perturb the families mod 2^N, N = v2(R)+1
random.seed(1)
bad = 0
for trial in range(300):
    m = random.randint(1, 3); n = random.randint(1, 3)
    if m <= n: f0, g0 = [2] + [0]*m, [2] + [0]*(n-1) + [3]
    else: f0, g0 = [2] + [0]*(m-1) + [3], [2] + [0]*n
    N = max(m, n) + 1
    fc = [c + 2**N*random.randint(-3, 3) for c in f0]; gc = [c + 2**N*random.randint(-3, 3) for c in g0]
    f = sum(c*x**(m-i) for i, c in enumerate(fc)); g = sum(c*x**(n-i) for i, c in enumerate(gc))
    if fc[0] <= 0 or gc[0] <= 0: continue
    _, _, B = bezout(f, g)
    if B % 2 == 0 or gcd(fc[0], gc[0]) % 2: bad += 1
print("perturbations of family (a) with even B or odd d:", bad)
