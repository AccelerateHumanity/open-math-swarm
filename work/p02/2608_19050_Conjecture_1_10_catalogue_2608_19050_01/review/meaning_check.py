"""Independent check of the meaning of the formal statement (floating point, not rigorous).
1. G computed from the paper's formula (10), beta from the paper's Bellman equation, brute force over all permutations k<=8
   and over all tree shapes k<=300: is Alt_k (Definition 1.9 / Lean altFun) a minimiser?
2. constant of part (1)."""
from math import log, sqrt, sinh, cosh
from itertools import permutations
from functools import lru_cache
def G(p, q):
    # min over a<b of (1+p log(b/a)+q log((1-a)/(1-b)))/(b-a); at the optimum g = phi(a)=phi(b)
    lo, hi = (sqrt(p)+sqrt(q))**2, 4*p+4*q+2
    for _ in range(200):
        g = (lo+hi)/2
        # roots of p/x+q/(1-x)=g : g x^2 -(g+p-q) x + p = 0
        B = g+p-q; D = B*B-4*g*p
        if D <= 0: lo = g; continue
        a = (B-sqrt(D))/(2*g) if p > 0 else 0.0
        b = (B+sqrt(D))/(2*g) if q > 0 else 1.0
        v = g*(b-a) - (p*log(b/a) if p > 0 else 0) - (q*log((1-a)/(1-b)) if q > 0 else 0)
        if v > 1: hi = g
        else: lo = g
    return hi
def Gdirect(p, q, n=400):
    best = 9e9
    for i in range(n):
        for j in range(i+1, n+1):
            a, b = i/n, j/n
            if (p > 0 and a == 0) or (q > 0 and b == 1): continue
            best = min(best, (1+(p*log(b/a) if p > 0 else 0)+(q*log((1-a)/(1-b)) if q > 0 else 0))/(b-a))
    return best
for p, q in [(0,0),(1,0),(0,1),(1,1),(2,5)]: print('G', p, q, G(p,q), 'direct grid', Gdirect(p,q))
@lru_cache(None)
def beta(pi):
    if not pi: return 0.0
    return G(beta(tuple(x for x in pi if x < pi[0])), beta(tuple(x for x in pi if x > pi[0])))
def lean_alt(k):
    return tuple((i+1 if i+1 < k else i) if i % 2 == 0 else i-1 for i in range(k))
def paper_alt(k):
    r = []
    for m in range(1, k//2+1): r += [2*m, 2*m-1]
    return tuple(r+([k] if k % 2 else []))
for k in range(0, 200): assert tuple(x+1 for x in lean_alt(k)) == paper_alt(k)
for k in range(1, 9):
    v = {p: beta(p) for p in permutations(range(k))}
    m = min(v.values()); print(k, 'Alt', v[lean_alt(k)], 'min', m, 'Id', v[tuple(range(k))], 'number of minimisers', sum(abs(x-m) < 1e-9 for x in v.values()))
    assert v[lean_alt(k)] <= m+1e-9
B = [0.0, 1.0]
for k in range(2, 301): B.append(min(G(B[j], B[k-1-j]) for j in range((k-1)//2+1)))
A = [0.0, 1.0]
for k in range(2, 4001): A.append(G(1.0, A[k-2]))
print('max |min_k - Alt_k|, k<=300', max(abs(a-b) for a, b in zip(A, B)))
f = lambda x: (1+x)*(1-log(x))/(8*(1-x))
print('constant', min(f(i/1e6) for i in range(1, 10**6)), 'beta(Alt_k)/k^2 at 4000', A[4000]/4000**2, '(sqrt increment/2)^2', ((sqrt(A[4000])-sqrt(A[3998]))/2)**2)
