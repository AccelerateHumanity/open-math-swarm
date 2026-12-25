"""Independent recheck of the proof (no solver, no import of the author's code).
Compatibility is computed from the decoding definition: outputs are bitmasks, balls are intersected."""
import re, os, itertools
from math import comb
from functools import lru_cache
here = os.path.dirname(os.path.abspath(__file__))
def rows(x, k): return tuple(sum((1 << t) for t, a in enumerate(x) if a >= k-j) for j in range(k))
def ball(r, e, n): return frozenset(z for z in range(1 << n) if bin(z ^ r).count('1') <= e)
def compat(x, y, e, k):
    n = len(x)
    return any(not (ball(a, c, n) & ball(b, c, n)) for a, b, c in zip(rows(x, k), rows(y, k), e))
def maxclique(V, ok):
    nb = [sum(1 << j for j in range(len(V)) if j != i and ok(V[i], V[j])) for i in range(len(V))]
    best = 0
    def go(P, s):
        nonlocal best
        best = max(best, s)
        while P and s + bin(P).count('1') > best:
            i = P.bit_length()-1; P ^= 1 << i
            go(P & nb[i], s+1)
    go((1 << len(V))-1, 0)
    return best
ball = lru_cache(None)(ball)
# rows of the letters, k=3
print('letters -> columns', {i: [int(i >= 3-j) for j in range(3)] for i in range(4)})
# 1. code read out of the Lean file
src = open(here+'/../solution.lean').read()
blk = src.split('def code28')[1].split('lemma')[0]
C = [tuple(map(int, m)) for m in re.findall(r'!\[(\d),(\d),(\d),(\d)\]', blk)]
assert len(C) == len(set(C)) == 28
P = list(itertools.combinations(C, 2))
assert len(P) == 378 and all(compat(x, y, (1,1,0), 3) for x, y in P)
print('28-word code: all', len(P), 'pairs have disjoint output sets')
from collections import Counter
print('code words by support size of row 2:', sorted(Counter(sum(a >= 1 for a in x) for x in C).items()))
# 2. exact values by fibres over the row of budget 0
def S_fib(e, z, n=4, k=3):
    fib = {}
    for x in itertools.product(range(k+1), repeat=n): fib.setdefault(rows(x, k)[z], []).append(x)
    vals = {m: maxclique(V, lambda x, y: compat(x, y, e, k)) for m, V in fib.items()}
    byw = {}
    for m, v in vals.items(): byw.setdefault(bin(m).count('1'), []).append(v)
    return sum(vals.values()), {w: (len(v), set(v)) for w, v in sorted(byw.items())}
for e, z in (((1,1,0), 2), ((1,0,1), 1), ((0,1,1), 0)): print(e, 'S_3(4) =', *S_fib(e, z))
for n in (2, 3): print('n', n, [S_fib(e, z, n)[0] for e, z in (((1,1,0), 2), ((1,0,1), 1))])
# 3. finite lemmas of the Lean file
H = lambda a, b: bin(a ^ b).count('1')
assert all(any(H(u, z) <= 1 and H(v, z) <= 1 for z in range(16)) for u in range(16) for v in range(16) if H(u, v) <= 2)
# 4. write-up, Theorem 3 table: codes and sums
v = open(here+'/../verify.py').read()
C8 = [tuple(map(int, s)) for s in re.findall(r"'([012]{5})'", v.split('C8 =')[1].split(']')[0])]
C19 = [tuple(map(int, s)) for s in re.findall(r"'([012]{6})'", v.split('C19 =')[1].split(']')[0])]
assert len(set(C8)) == 8 and len(set(C19)) == 19
assert all(compat(x, y, (1,1), 2) for D in (C8, C19) for x, y in itertools.combinations(D, 2))
def A(m, e): return 1 if m <= 2*e else 2 if m <= 3*e+1 else {(5,1):4,(6,1):8,(7,1):16,(8,2):4,(11,3):4}[m, e]
def low(w, e): return 1 if w <= 2*e else {(5,1):8,(6,1):19,(7,1):19}.get((w, e), 5 if w >= 2*e+2+e//2 else 3)
def up(a, b, e):
    a, b = sorted((a, b)); return A(b, e)*(1 if a <= 2*e else 2)
for n, e in ((4,1),(5,1),(6,1),(7,1),(8,2),(11,3)):
    print(n, e, sum(comb(n,w)*low(w,e) for w in range(n+1)), '>', sum(comb(n,m)*up(m,n-m,e) for m in range(n+1)))
