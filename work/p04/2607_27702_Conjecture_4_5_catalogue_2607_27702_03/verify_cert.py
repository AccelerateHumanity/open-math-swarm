# Independent pure-Python verifier (no PARI) of a certificate produced by gen_cert.py.
# Proves: f lies in F_{<=K} M cap Z[[q]] but not in L_NBAD = sum_{|lambda|<=NBAD} Z g(lambda).
import sys, json
from fractions import Fraction
C = json.load(open(sys.argv[1]))
K, NBAD, NGOOD, N = C["K"], C["NBAD"], C["NGOOD"], C["N"]
L = N + 1
def mul(a, b):
    c = [0]*L
    for i, x in enumerate(a):
        if x:
            for j in range(L - i):
                c[i+j] += x*b[j]
    return c
def sigma(n, k): return sum(d**k for d in range(1, n+1) if n % d == 0)
E2 = [1] + [-24*sigma(n,1) for n in range(1, L)]
E4 = [1] + [240*sigma(n,3) for n in range(1, L)]
E6 = [1] + [-504*sigma(n,5) for n in range(1, L)]
one = [1] + [0]*N
# x_m = q^m/(1-q^m)^2 = sum_{j>=1} j q^{jm}
# A_r = e_r(x_1, x_2, ...) via prod_m (1 + t x_m), truncated
A = [one] + [[0]*L for _ in range(NGOOD)]
for m in range(1, L):
    xm = [0]*L
    for j in range(1, N//m + 1): xm[j*m] = j
    for r in range(NGOOD, 0, -1):
        A[r] = [u+v for u, v in zip(A[r], mul(xm, A[r-1]))]
def partitions(n, maxp=None):
    if maxp is None: maxp = n
    if n == 0: yield (); return
    for p in range(min(n, maxp), 0, -1):
        for rest in partitions(n-p, p): yield (p,) + rest
cache = {(): one}
def Amu(mu):
    mu = tuple(sorted(mu, reverse=True))
    if mu not in cache: cache[mu] = mul(Amu(mu[:-1]), A[mu[-1]])
    return cache[mu]
f = [int(x) for x in C["f_coeffs"]]
assert len(f) == L
# 1. f = integer combination of A_mu, |mu| <= NGOOD  (so f in G_Z subset M_Z, f in F_{<=2 NGOOD} M)
s = [0]*L
for mu, c in C["A_comb"]:
    assert sum(mu) <= NGOOD
    c = int(c); s = [u + c*v for u, v in zip(s, Amu(mu))]
assert s == f, "A-combination mismatch"
print("1. f = integer combination of", len(C["A_comb"]), "products A_mu with |mu| <=", NGOOD, ": OK")
# 2. f = rational combination of E2^a E4^b E6^c of weight <= K
pw = {}
def Emon(a, b, c):
    key = (a, b, c)
    if key not in pw:
        r = one
        for _ in range(a): r = mul(r, E2)
        for _ in range(b): r = mul(r, E4)
        for _ in range(c): r = mul(r, E6)
        pw[key] = r
    return pw[key]
s = [Fraction(0)]*L
for (a, b, c), co in C["E_comb"]:
    assert 2*a + 4*b + 6*c <= K
    co = Fraction(co); s = [u + co*v for u, v in zip(s, Emon(a, b, c))]
assert s == [Fraction(x) for x in f], "E-combination mismatch"
print("2. f agrees to O(q^%d) with a Q-combination of monomials of weight <= %d: OK" % (L, K))
# 3. truncation to q^0..q^N is injective on F_{<= 2 NGOOD} M: rank of truncated monomials mod p = their number
p = 1000000007
mons = [(a, b, c) for a in range(NGOOD+1) for b in range(NGOOD+1) for c in range(NGOOD+1) if a + 2*b + 3*c <= NGOOD]
rows = [[x % p for x in Emon(*m)] for m in mons]
rank = 0; col = 0
M = rows
for col in range(L):
    piv = next((i for i in range(rank, len(M)) if M[i][col]), None)
    if piv is None: continue
    M[rank], M[piv] = M[piv], M[rank]
    inv = pow(M[rank][col], p-2, p)
    M[rank] = [x*inv % p for x in M[rank]]
    for i in range(len(M)):
        if i != rank and M[i][col]:
            t = M[i][col]; M[i] = [(x - t*y) % p for x, y in zip(M[i], M[rank])]
    rank += 1
assert rank == len(mons), (rank, len(mons))
print("3. truncated monomials of weight <= %d have full rank %d mod p: truncation injective on F_{<=%d}M: OK" % (2*NGOOD, rank, 2*NGOOD))
# 4. functional y: integral on every A_mu with |mu| <= NBAD, non-integral on f
y = [Fraction(x) for x in C["y"]]
den = 1
for v in y: den = den*v.denominator // __import__('math').gcd(den, v.denominator)
Y = [int(v*den) for v in y]
cnt = 0
for n in range(NBAD+1):
    for mu in partitions(n):
        val = sum(a*b for a, b in zip(Y, Amu(mu)))
        assert val % den == 0, ("y not integral on", mu)
        cnt += 1
yf = Fraction(sum(a*b for a, b in zip(Y, f)), den)
assert yf.denominator != 1
print("4. y(A_mu) in Z for all", cnt, "partitions mu with |mu| <=", NBAD, "; y(f) has denominator", yf.denominator, ": OK")
print("CONCLUSION: f in F_{<=%d} M cap Z[[q]] but f not in sum_{|lambda|<=%d} Z g(lambda)." % (K, NBAD))
