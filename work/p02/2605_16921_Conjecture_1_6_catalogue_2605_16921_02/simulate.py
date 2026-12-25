"""Illustration for d=2 (the proof does not use it).
1. Checks the elementary three-point lemma (Lemma 4) exactly on all pairs of fractions with denominator 60.
2. Samples Lambda = {x/h : (x,h) in L, 0<h<=1} for Hecke lattices
   L = p^(-1/3){(a,b,c) in Z^3 : c = r a + s b mod p}, r,s uniform (equidistributed to Haar as p -> oo),
   and prints mean, variance and P(empty) of the number of points in a square of side S."""
import math
from fractions import Fraction as F
import numpy as np

def third(a, b):
    """integers (p,q) and t with 0<pa+qb<=1, qb=t(pa+qb), t in [-3,-1/2] or [3/2,4]"""
    if b > a:
        q, p, t = third(b, a); return p, q, 1 - t
    if 3 * b >= 2 * a: p, q = -1, 2
    else:
        k = 1
        while 3 * k * b < a: k += 1
        p, q = 1, -k
    return p, q, q * b / (p * a + q * b)
for i in range(1, 61):
    for j in range(1, 61):
        a, b = F(i, 60), F(j, 60); p, q, t = third(a, b); h = p * a + q * b
        assert 0 < h <= 1 and q * b == t * h and (-3 <= t <= F(-1, 2) or F(3, 2) <= t <= 4)
print("three-point lemma: 3600 pairs checked")

rng = np.random.default_rng(1); p = 1000003; sc = p ** (1 / 3); S = 3.0; N = 4000
M = int(S / 2 * sc) + 1
A, B = np.meshgrid(np.arange(-M, M + 1), np.arange(-M, M + 1), indexing="ij"); A = A.ravel(); B = B.ravel()
cnt = []
for _ in range(N):
    r, s = map(int, rng.integers(0, p, 2)); c = (r * A + s * B) % p
    m = (c >= 1) & (c <= int(sc)) & (np.abs(A) <= S / 2 * c) & (np.abs(B) <= S / 2 * c)
    cnt.append(len({(F(int(a), int(z)), F(int(b), int(z))) for a, b, z in zip(A[m], B[m], c[m])}))
cnt = np.array(cnt); z3 = sum(1 / k ** 3 for k in range(1, 100000)); mu = S * S / 3 / z3
print("expected mean", mu, "| mean", cnt.mean(), "variance", cnt.var())
print("P(empty)", (cnt == 0).mean(), "| Poisson", math.exp(-mu))
