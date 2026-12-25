"""Independent recheck of the PROOF review (exact arithmetic, plain Python).
Symbolic part: polynomials in t and b_ij are dicts monomial -> int.
"""
import itertools, random
from collections import defaultdict
def padd(p, q, s=1):
    r = defaultdict(int, p)
    for m, c in q.items(): r[m] += s*c
    return {m: c for m, c in r.items() if c}
def pmul(p, q):
    r = defaultdict(int)
    for m, c in p.items():
        for k, d in q.items(): r[tuple(sorted(m+k))] += c*d
    return {m: c for m, c in r.items() if c}
def mul(A, B):
    n = len(A); R = [[{} for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            for k in range(n): R[i][j] = padd(R[i][j], pmul(A[i][k], B[k][j]))
    return R
def lin(A, B, s): return [[padd(x, y, s) for x, y in zip(r, q)] for r, q in zip(A, B)]
def Q(X, Y):
    XX = mul(X, X)
    return lin(mul(mul(X, Y), XX), mul(mul(XX, Y), X), -1)
def zero(M): return all(not e for r in M for e in r)
con = lambda c: {(): c} if c else {}
var = lambda s: {(s,): 1}
for n in range(2, 6):
    B = [[var(f"b{i}{j}") for j in range(n)] for i in range(n)]
    diag = lambda d: [[d[i] if i == j else {} for j in range(n)] for i in range(n)]
    # Q(A,B)=0 identically in t and all b_ij, for tI and every t e_ii
    assert zero(Q(diag([var("t")]*n), B))
    for i in range(n):
        assert zero(Q(diag([var("t") if k == i else {} for k in range(n)]), B))
    # control: Q does see a generic diagonal matrix
    assert not zero(Q(diag([var(f"d{i}") for i in range(n)]), B))
    # witness
    X = diag([con(1)]+[con(2)]*(n-1)); J = [[con(1)]*n for _ in range(n)]
    W = Q(X, J); assert W[0][1] == {(): 2}, W
    # substitution R(U,V)=Q(U+V,U): R(Y,X-Y)=Q(X,Y); R(B,A-B)=Q(A,B)=0
    Y = J; V = lin(X, Y, -1); assert Q(lin(Y, V, 1), Y) == W
    A = diag([var("t")]+[{}]*(n-1)); C = lin(A, B, -1)
    assert zero(Q(lin(B, C, 1), B))
    print("n =", n, "Q checks ok; Q(X,J)[1,2] = 2")

# Theorem 2 (write-up only), n = 2: compose D_1, D_2 on the Capelli polynomial.
def m2(A, B): return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(2)) for j in range(2)) for i in range(2))
def sgn(p): return (-1)**sum(p[i] > p[j] for i in range(len(p)) for j in range(i+1, len(p)))
PS = [(p, sgn(p)) for p in itertools.permutations(range(4))]
def f(y, z):
    T = [[0, 0], [0, 0]]
    for p, s in PS:
        M = z[0]
        for i in range(4): M = m2(m2(M, y[p[i]]), z[i+1])
        for i in range(2):
            for j in range(2): T[i][j] += s*M[i][j]
    return T
def D(ks, X, y, z):
    """D_{k1}...D_{kr} f evaluated by choosing the slot for each operator."""
    pw = [((1, 0), (0, 1))]
    for _ in range(3): pw.append(m2(pw[-1], X))
    T = [[0, 0], [0, 0]]
    for js in itertools.product(range(4), repeat=len(ks)):
        w = list(y)
        for k, j in zip(ks, js): w[j] = m2(pw[k], w[j])
        F = f(w, z)
        for i in range(2):
            for j in range(2): T[i][j] += F[i][j]
    return T
random.seed(1); nz = 0
for _ in range(20):
    rm = lambda: tuple(tuple(random.randint(-4, 4) for _ in range(2)) for _ in range(2))
    X = rm(); y = [rm() for _ in range(4)]; z = [rm() for _ in range(5)]
    F = f(y, z); nz += any(map(any, F)); X2 = m2(X, X)
    p = {1: X[0][0]+X[1][1], 2: X2[0][0]+X2[1][1]}
    for ks in [(1,), (2,), (1, 1), (2, 1), (1, 2), (1, 1, 2)]:
        c = 1
        for k in ks: c *= 2*p[k]
        assert D(ks, X, y, z) == [[c*e for e in r] for r in F]
assert nz
print("n = 2 trace identity and compositions ok on 20 random integer inputs,", nz, "with f != 0")
