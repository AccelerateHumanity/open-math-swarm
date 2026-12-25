"""Rigorous check of L(q,k) < KM(q,k) for 3 <= k, 2k-3 <= q <= QMAX (all integers q, not only prime powers).
L(q,k) = 1/(1 + q/(q-1) * sum_{i=1}^{k-2} (q-1)^i / (q-2)_i)   [paper's (21): power over falling factorial]
KM(q,k) = min_{0<=j<=k-2} (q)_{j+1}/q^{j+1} * log_q((q-j)/(k-j-1))  [paper's (4)]
L is computed exactly (rationals); logs are enclosed by rigorous rational bounds (atanh series with tail bound),
all rounding directed outward to multiples of 2^-P."""
from fractions import Fraction as F
import sys
P = 1 << 120
def down(x): return F((x.numerator * P) // x.denominator, P)
def up(x):   return F(-((-x.numerator * P) // x.denominator), P)
def log_bounds(y):
    """rigorous (lo, hi) with lo <= ln(y) <= hi, y rational > 1"""
    y = F(y); assert y > 1
    # reduce: ln y = n ln2 + ln(y/2^n) with y/2^n in [1,2)
    n = 0
    while y >= 2: y /= 2; n += 1
    def ln_small(y):
        z = (y - 1) / (y + 1)  # in [0,1/3)
        z2 = z * z; s = F(0); t = z; N = 0
        while True:
            s = down(s + down(t / (2 * N + 1)))
            t = up(t * z2); N += 1
            if t < F(1, 1 << 130): break
        lo = 2 * s
        tail = up(t / ((2 * N + 1) * (1 - z2)))
        hi = 2 * up(s + tail) + F(2*(N+5), P)  # generous allowance for rounding of partial sums
        return lo, hi
    l2lo, l2hi = ln_small(F(2))
    llo, lhi = ln_small(y) if y > 1 else (F(0), F(0))
    return llo + n * l2lo, lhi + n * l2hi
_cache = {}
def lb(y):
    y = F(y)
    if y not in _cache: _cache[y] = log_bounds(y)
    return _cache[y]
def check(q, k):
    S = F(0); num = 1; den = 1
    for i in range(1, k - 1):
        num *= (q - 1); den *= (q - 1 - i)  # (q-2)_i = prod_{t=0}^{i-1} (q-2-t)
        S += F(num, den)
    L = 1 / (1 + F(q, q - 1) * S)
    lq_lo, lq_hi = lb(q)
    coef = F(1); worst = None
    for j in range(0, k - 1):
        coef *= F(q - j, q)
        lo_num, _ = lb(F(q - j, k - j - 1))
        km_lo = coef * lo_num / lq_hi
        if worst is None or km_lo < worst: worst = km_lo
    return L < worst, float(L), float(worst)
QMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 60
bad = []; minratio = (10, None)
for q in range(3, QMAX + 1):
    for k in range(3, (q + 3) // 2 + 1):
        ok, L, km = check(q, k)
        if not ok: bad.append((q, k, L, km))
        if km / L < minratio[0]: minratio = (km / L, (q, k))
print("QMAX", QMAX, "failures:", bad)
print("min KM_lowerbound / L =", minratio)
