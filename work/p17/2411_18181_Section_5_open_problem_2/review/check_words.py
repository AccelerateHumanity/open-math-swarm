"""Independent finite checks for steps 5 and 6 (signed words).

A word on the letters 0..n-1 is a tuple of (letter, sign). By relabelling, an invariant equivalence
on words with n letters is a subgroup H_n of the signed permutations B_n:
v is in H_n iff id_n ~ v.
(I)  For every v in B_n, n <= NMAX, compute the smallest substitution-invariant equivalence (on words
     with <= NMAX letters) containing id ~ v, and check that it is one of the seven listed ones;
     also that joins of two of the seven are among the seven.
(II) For each of the seven relations X, compute which v in B_n, n <= 4, X does not distinguish from
     id_n (all placements with offsets in -2..2), and compare with the expected one of the seven.
"""
import itertools, sys
import numpy as np
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 4

def B(n):
    return [tuple(zip(p, s)) for p in itertools.permutations(range(n))
            for s in itertools.product((1, -1), repeat=n)]
def rev(w): return tuple((a, -e) for a, e in reversed(w))
def ident(n): return tuple((i, 1) for i in range(n))
def act(g, w):          # substitute g[i] for the letter i in w
    return tuple((g[a][0], g[a][1] * e) for a, e in w)
def closure(gens, n):
    seen = {ident(n)}; todo = [ident(n)]
    while todo:
        w = todo.pop()
        for g in gens:
            x = act(w, g)
            if x not in seen: seen.add(x); todo.append(x)
    return seen
def compositions(total, parts):
    if parts == 0:
        if total == 0: yield ()
        return
    for k in range(total + 1):
        for r in compositions(total - k, parts - 1): yield (k,) + r
def images(v, n, m):
    """sigma(id_n), sigma(v), with sigma(i) consecutive positive blocks of total length m;
    every other sigma differs from one of these by a relabelling."""
    for c in compositions(m, n):
        st = [sum(c[:i]) for i in range(n)]
        out = ()
        for a, e in v:
            b = tuple((x, 1) for x in range(st[a], st[a] + c[a]))
            out += b if e == 1 else rev(b)
        yield out
def generate(pairs):    # pairs: list of (n, v); smallest invariant family up to NMAX
    H = {n: {ident(n)} for n in range(1, NMAX + 1)}
    gens = {n: set() for n in H}
    new = list(pairs)
    while new:
        for n, v in new:
            for m in H:
                gens[m].update(x for x in images(v, n, m) if x not in H[m])
        new = []
        for m in H:
            if gens[m]:
                old = H[m]
                C = closure(list(gens[m] | old) if len(old) < 50 else list(gens[m]) + list(old)[:50], m)
                if not old <= C: C = closure(list(C | old), m)
                if C != old:
                    new += [(m, x) for x in C - old]
                    H[m] = C
                gens[m] = set()
    return tuple(frozenset(H[n]) for n in H)
def expected(name):
    res = []
    for n in range(1, NMAX + 1):
        S = set()
        for v in B(n):
            pos = all(e == 1 for _, e in v)
            r = rev(v); rpos = all(e == 1 for _, e in r)
            rot = lambda w: any(w == ident(n)[i:] + ident(n)[:i] for i in range(n))
            idd = lambda w: w == ident(n)
            t = {'N': True, 'A': pos or rpos, 'succ': pos, 'S': rot(v) or rot(r), 'C': rot(v),
                 'B': idd(v) or idd(r), '<': idd(v)}[name]
            if t: S.add(v)
        res.append(frozenset(S))
    return tuple(res)
names = ['N', 'A', 'succ', 'S', 'C', 'B', '<']
EXP = {k: expected(k) for k in names}
assert len(set(EXP.values())) == 7
inv = {v: k for k, v in EXP.items()}
from collections import Counter
for n in range(1, NMAX + 1):
    cnt = Counter()
    for v in B(n):
        g = generate([(n, v)])
        cnt[inv.get(g, 'OTHER')] += 1
    print('I  n =', n, dict(cnt), flush=True)
    assert 'OTHER' not in cnt
for a in names:
    for b in names:
        J = [(n, v) for n in range(1, NMAX + 1) for v in EXP[a][n-1] | EXP[b][n-1]]
        assert generate(J) in inv, (a, b)
print('I  joins of two of the seven stay among the seven')

def btw(a, b, c): return ((a < b) & (b < c)) | ((a > b) & (b > c))
REL = {'<': (2, lambda x, y: x < y), 'succ': (2, lambda x, y: y == x + 1),
       'N': (2, lambda x, y: abs(x - y) == 1), 'B': (3, btw),
       'C': (3, lambda a, b, c: ((a < b) & (b < c)) | ((b < c) & (c < a)) | ((c < a) & (a < b))),
       'S': (4, lambda a, b, c, d: (btw(a, b, c) | btw(a, d, c)) & (btw(b, a, d) | btw(b, c, d))),
       'A': (4, lambda x, y, z, t: (x - y == z - t) & (abs(x - y) == 1))}
for name in names:
    k, f = REL[name]
    for n in range(1, min(NMAX, 4) + 1):
        def table(w):
            P = np.zeros((n, 5), dtype=np.int64)
            for pos, (a, e) in enumerate(w):
                P[a] = 1000 * pos + e * np.arange(-2, 3)
            P = P.ravel()
            return f(*np.meshgrid(*[P] * k, indexing='ij', sparse=True))
        T = table(ident(n))
        K = frozenset(v for v in B(n) if np.array_equal(np.broadcast_to(T, (5*n,)*k), np.broadcast_to(table(v), (5*n,)*k)))
        assert K == EXP[name][n - 1], (name, n)
print('II the seven relations have exactly the expected invariance on words with <= 4 letters')
