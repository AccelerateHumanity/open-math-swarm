"""Independent check of the counterexample to Conjecture 5.3 of arXiv:2604.06615.

(1) For lambda=(1^n), mu=empty, theta=(n): computes E^theta = sum_nu s_nu(y) Imm_nu H(1,0,0,...) from the
    definition for n=5 (characters by the Frobenius formula, Kostka numbers by counting tableaux), and compares with
    sum over compositions of p_alpha and with the closed formulas.
(2) Exact threshold N_0(n): number of variables from which the Hessian at beta=(n-2)e_1 has two positive eigenvalues.
"""
import itertools, sympy as sp
from fractions import Fraction
from collections import Counter

def partitions(n, mx=None):
    mx = n if mx is None else mx
    if n == 0: yield (); return
    for k in range(min(n, mx), 0, -1):
        for p in partitions(n-k, k): yield (k,)+p

def kostka(nu, mu):
    cells = [(i, j) for i, r in enumerate(nu) for j in range(r)]; cnt = 0
    for f in set(itertools.permutations([k for k, m in enumerate(mu) for _ in range(m)])):
        T = dict(zip(cells, f))
        cnt += all((j == 0 or T[i, j-1] <= T[i, j]) and (i == 0 or T[i-1, j] < T[i, j]) for i, j in cells)
    return cnt

def cyc(p):
    seen = set(); c = []
    for i in range(len(p)):
        l = 0
        while i not in seen: seen.add(i); i = p[i]; l += 1
        if l: c.append(l)
    return tuple(sorted(c, reverse=True))

def pcoef(rho, mu):   # coefficient of x^mu in p_rho
    if any(m < 0 for m in mu): return 0
    if not rho: return int(not any(mu))
    return sum(pcoef(rho[1:], mu[:j]+(mu[j]-rho[0],)+mu[j+1:]) for j in range(len(mu)))

def char(nu, rho):    # Frobenius character formula
    k = len(nu); t = 0
    for s in itertools.permutations(range(k)):
        sg = (-1)**sum(s[a] > s[b] for a in range(k) for b in range(a+1, k))
        t += sg*pcoef(rho, tuple(nu[i]-i+s[i] for i in range(k)))
    return t

n = 5
hessen = [p for p in itertools.permutations(range(n)) if all(1-i+p[i] >= 0 for i in range(n))]
I = {nu: sum(char(nu, cyc(p)) for p in hessen) for nu in partitions(n)}
print("Imm_nu H at x=(1,0,..):", I)
fromdef = {mu: sum(kostka(nu, mu)*I[nu] for nu in I) for mu in partitions(n)}
comps = [c for k in range(1, n+1) for c in itertools.product(range(1, n+1), repeat=k) if sum(c) == n]
frompow = {mu: sum(pcoef(c, mu) for c in comps) for mu in partitions(n)}
print("E^(5) monomial coefficients:", fromdef); assert fromdef == frompow

def abcd(n): return (2**(n-1), Fraction(2)**(n-3)*(n+2), Fraction(2)**(n-6)*(n*n+9*n+4), Fraction(2)**(n-5)*n*(n+5))
assert abcd(5) == tuple(fromdef[m] for m in [(5,), (4,1), (3,2), (3,1,1)])
for n in range(3, 11):   # closed formulas against the power sum expansion, generating function in three variables
    x, y, t = sp.symbols('x y t')
    g = lambda z: z*t/(1-z*t)
    def co(vec):
        # coefficient via dynamic programming on compositions: E = sum_alpha prod p_{alpha_i}
        from functools import lru_cache
        @lru_cache(None)
        def f(v):
            if not any(v): return 1
            return sum(f(v[:j]+(v[j]-k,)+v[j+1:]) for j in range(len(v)) for k in range(1, v[j]+1))
        return f(vec)
    A, B, C, D = abcd(n)
    assert (co((n,)), co((n-1, 1)), co((n-2, 2)), co((n-2, 1, 1))) == (A, B, C, D), n
for n in range(2, 13):
    A, B, C, D = abcd(n)
    N0 = next((N for N in range(2, 2000) if A*(N-1)*(C+(N-2)*D) > (B*(N-1))**2), None)
    print("n", n, "fails at beta=(n-2)e_1 from N =", N0)
