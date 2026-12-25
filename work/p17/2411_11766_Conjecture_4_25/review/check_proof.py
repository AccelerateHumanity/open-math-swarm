"""Brute-force checks of the key facts for Conjecture 4.25 (arXiv:2411.11766).
A set-valued functor X on {0->1} is (n0, n1, f) with f : range(n0) -> range(n1)."""
from itertools import product, combinations

def functors(m):
    for a in range(m+1):
        for b in range(m+1):
            for f in product(range(b), repeat=a):
                yield (a, b, f)

def subsets(n):
    return [frozenset(c) for k in range(n+1) for c in combinations(range(n), k)]

def subs(X):
    a, b, f = X
    return [(A, B) for A in subsets(a) for B in subsets(b) if all(f[x] in B for x in A)]

def le(P, Q): return P[0] <= Q[0] and P[1] <= Q[1]
def meet(P, Q): return (P[0] & Q[0], P[1] & Q[1])
def least(L):
    c = [P for P in L if all(le(P, Q) for Q in L)]
    assert len(c) == 1; return c[0]
def greatest(L):
    c = [P for P in L if all(le(Q, P) for Q in L)]
    assert len(c) == 1; return c[0]

def nats(X, Y):
    a, b, f = X; c, d, g = Y
    for h0 in product(range(c), repeat=a):
        for h1 in product(range(d), repeat=b):
            if all(h1[f[x]] == g[h0[x]] for x in range(a)):
                yield h0, h1

# 1. connectives and quantifiers: universal property versus stagewise clauses (mem_* lemmas)
n = 0
for X in functors(3):
    a, b, f = X; S = subs(X)
    assert least(S) == (frozenset(), frozenset())
    for P in S:
        for Q in S:
            j = least([D for D in S if le(P, D) and le(Q, D)])
            assert j == (P[0] | Q[0], P[1] | Q[1])
            i = greatest([D for D in S if le(meet(D, P), Q)])
            i1 = frozenset(y for y in range(b) if y not in P[1] or y in Q[1])
            i0 = frozenset(x for x in range(a) if (x not in P[0] or x in Q[0]) and f[x] in i1)
            assert i == (i0, i1); n += 1
q = 0
for X in functors(2):
    for Y in functors(2):
        SX, SY = subs(X), subs(Y)
        for h0, h1 in nats(X, Y):
            pb = {B: (frozenset(x for x in range(X[0]) if h0[x] in B[0]),
                      frozenset(x for x in range(X[1]) if h1[x] in B[1])) for B in SY}
            for P in SX:
                e = least([B for B in SY if le(P, pb[B])])
                assert e == (frozenset(h0[x] for x in P[0]), frozenset(h1[x] for x in P[1]))
                g = greatest([B for B in SY if le(pb[B], P)])
                g1 = frozenset(y for y in range(Y[1]) if all(x in P[1] for x in range(X[1]) if h1[x] == y))
                g0 = frozenset(y for y in range(Y[0]) if Y[2][y] in g1
                               and all(x in P[0] for x in range(X[0]) if h0[x] == y))
                assert g == (g0, g1); q += 1
print("connective cases", n, "quantifier cases", q)

# 2. exponentials (A=>B)(d) = Nat(y_d x A, B); y_0 = 1, y_1 = U
U = (0, 1, ())
def prod(X, Y):
    return (X[0]*Y[0], X[1]*Y[1], tuple(X[2][x]*Y[1] + Y[2][y] for x in range(X[0]) for y in range(Y[0])))
Y0, Y1 = (1, 1, (0,)), U
exp = lambda A, B: (sum(1 for _ in nats(prod(Y0, A), B)), sum(1 for _ in nats(prod(Y1, A), B)))
print("0^U sizes at (0,1):", exp(U, (0, 0, ())))
bad0 = 0; tot = 0
for A in functors(2):
    for B in functors(2):
        e = exp(A, B); tot += 1
        assert e[1] == B[1]**A[1]          # evaluation at 1 preserves exponentials (cardinality)
        bad0 += e[0] != B[0]**A[0]
print("pairs", tot, "evaluation at 0 fails for", bad0)
print("Omega sizes (sieves):", len(subs(Y0)), len(subs(Y1)))
