"""Exact exception sets {n : b_{2,k}(n) < b_{2,k+1}(n)}, for ALL n, k even (see writeup, section 4)."""
import sys
import numpy as np
from math import ceil
from fractions import Fraction
from functools import lru_cache
@lru_cache(None)
def gb(n, k):                      # Gaussian binomial in x (list of coefficients)
    if k < 0 or k > n: return (0,)
    if k == 0 or k == n: return (1,)
    a, b = gb(n-1, k-1), gb(n-1, k)
    r = [0]*(k*(n-k)+1)
    for i, x in enumerate(a): r[i] += x
    for i, x in enumerate(b): r[i+k] += x
    return tuple(r)
def add_terms(K, sign, T):         # T[s][e] : coefficient of q^e/(1-q^{2s}) in F_K
    for l in range(K):
        a = K-1-l; c = a//2+1; r0 = 1 if a % 2 == 0 else 3
        B = gb(l+c-1, c-1)
        for i in range(c):
            C = gb(c-1, i); s = l+1+i
            conv = np.convolve(np.array(B, dtype=object), np.array(C, dtype=object))
            d = T.setdefault(s, {})
            for t, v in enumerate(conv):
                e = r0*s+2*c-2+i*(i-1)+2*t
                d[e] = d.get(e, 0)+sign*(-1)**i*int(v)
def run(k):
    T = {}; add_terms(k, 1, T); add_terms(k+1, -1, T)
    # H_1 = (F_k-F_{k+1})/(1-q): coefficient = sum over terms of (floor((m-e)/2s)+1) for m>=e
    delta = sum(Fraction(v, 2*s) for s, d in T.items() for v in d.values())
    assert delta == Fraction(1, 2)*(Fraction(1, k)-Fraction(1, k+1))
    emax = max(e for d in T.values() for e in d)
    low = Fraction(0)
    for s, d in T.items():
        sl = sum(Fraction(v, 2*s) for v in d.values()); p = 2*s; best = None
        for rho in range(p):
            m = emax+p-(emax % p)+rho
            val = sum(v*((m-e)//p+1) for e, v in d.items())-sl*m
            best = val if best is None else min(best, val)
        low += best
    N = max(emax, ceil(-low/delta), 20000)+1      # for m>=N: H_1(m) >= delta*m+low >= 0
    if N > 6*10**7: raise SystemExit(f"k={k}: N={N} too large, not done")
    H = np.zeros(N+1, dtype=np.int64)
    for s, d in T.items():
        p = 2*s
        first = np.zeros(p*((N+p)//p), dtype=np.int64)
        for e, v in d.items():
            if e <= N: first[e] += v
        H += np.cumsum(first.reshape(-1, p), axis=0).reshape(-1)[:N+1]
    np.cumsum(H, out=H); assert abs(H).max() < 2**50
    X = 400                                       # exact D(n) for n<=X, exceptions, T0
    ex = [int(x) for x in H[:X+1]]
    for o in range(3, X+1, 2):
        for n in range(o, X+1): ex[n] += ex[n-o]
    exc = [n for n in range(X+1) if ex[n] < 0]
    n0 = exc[-1]+1 if exc else 0; T0 = -sum(ex[n] for n in exc)
    def last(a):
        z = np.nonzero(a < 0)[0]
        return int(z[-1])+1 if len(z) else 0
    # Invariant: H is an entrywise LOWER bound of H_j on [0,len), and H_j>=0 on [W,oo).
    W = W1 = last(H); j = 1; CAP = 2**36
    while True:
        j += 1; o = 2*j-1; M = max(W, X)+2*X+10  # M>=W+o, as o<=X+1
        if M > len(H):
            if len(H) < W+o: raise SystemExit("extend N")
            M = len(H)
        H = np.minimum(H[:M], CAP); assert H.min() > -CAP
        rows = (M+o-1)//o
        buf = np.zeros(rows*o, dtype=np.int64); buf[:M] = H
        assert rows < 2**26
        H = np.cumsum(buf.reshape(-1, o), axis=0).reshape(-1)[:M]
        # H_{j-1}>=0 on [W,oo); if H_j>=0 on [W2,W+o) with W2<=W then H_j>=0 on [W2,oo)
        Wold, W = W, last(H)
        assert W <= Wold, "window"
        J = j
        # final test: H_J>=T0 on [2J+1, max(Wold,2J+1)+2J-1) => on [2J+1,oo)
        end = max(Wold, 2*J+1)+2*J-1
        if n0 <= 2*J+1 <= X and end <= M and (H[2*J+1:end] >= T0).all():
            return N, W1, J, T0, exc
        if 2*J+1 > X: raise SystemExit(f"k={k}: J limit, W={W}")
if __name__ == "__main__":
    for k in range(int(sys.argv[1]), int(sys.argv[2])+1, 2):
        N, W, J, T0, exc = run(k)
        print(f"k={k} N={N} W1={W} J={J} T0={T0} #exc={len(exc)} exceptions={exc}", flush=True)
