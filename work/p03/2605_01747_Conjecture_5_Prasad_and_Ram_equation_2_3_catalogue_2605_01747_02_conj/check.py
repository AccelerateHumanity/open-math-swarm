"""Independent brute-force check of Conjecture 5 (eq. (2.3)) of arXiv:2605.01747.

For a prime p (field F_p), n = 3m, a matrix T in M_n(F_p):
  sigma = #{ m-dim W : W + TW + T^2 W = F_p^n }  (dimension count forces direct sum)
  Y_j   = #{ W1 c W2 c W3 T-invariant, dim W_i/W_{i-1} = j_i }
RHS(c) = c * sum_j q^{(sum C(j_i,2) - g(j))/3} Y_j w^{j2+2j3}
Exact arithmetic in Q[w], w^2 = -1 - w.  Prints sigma, bare sum S (prefactor 1),
and the ratio sigma / S.
Usage: python3 check.py
"""
import itertools, random
from fractions import Fraction
from math import comb


def g(j1, j2, j3):
    return 2 * j2 + j3 if (j2 + 2 * j3) % 3 == 2 else j2 + 2 * j3


def rref(rows, p):
    rows = [list(r) for r in rows]
    piv = []
    r = 0
    ncol = len(rows[0]) if rows else 0
    for c in range(ncol):
        k = next((i for i in range(r, len(rows)) if rows[i][c] % p), None)
        if k is None:
            continue
        rows[r], rows[k] = rows[k], rows[r]
        inv = pow(rows[r][c], p - 2, p)
        rows[r] = [x * inv % p for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] % p:
                f = rows[i][c]
                rows[i] = [(a - f * b) % p for a, b in zip(rows[i], rows[r])]
        piv.append(c)
        r += 1
    return tuple(tuple(x) for x in rows[:r])


def subspaces(n, d, p):
    """all d-dim subspaces of F_p^n as canonical RREF tuples"""
    out = []
    for piv in itertools.combinations(range(n), d):
        free = [(i, c) for i in range(d) for c in range(n)
                if c > piv[i] and c not in piv]
        for vals in itertools.product(range(p), repeat=len(free)):
            M = [[0] * n for _ in range(d)]
            for i in range(d):
                M[i][piv[i]] = 1
            for (i, c), v in zip(free, vals):
                M[i][c] = v
            out.append(tuple(tuple(r) for r in M))
    return out


def apply(T, v, p):
    n = len(v)
    return tuple(sum(T[i][k] * v[k] for k in range(n)) % p for i in range(n))


def rank(rows, p):
    return len(rref(rows, p)) if rows else 0


def contains(A, B, p):  # B subset of A (row spaces)
    return rank(list(A) + list(B), p) == len(A)


def data(T, m, p):
    n = 3 * m
    sigma = 0
    for W in subspaces(n, m, p):
        TW = [apply(T, v, p) for v in W]
        T2W = [apply(T, v, p) for v in TW]
        if rank(list(W) + TW + T2W, p) == n:
            sigma += 1
    inv = {}
    for d in range(n + 1):
        L = []
        for W in subspaces(n, d, p):
            if d == 0 or contains(W, [apply(T, v, p) for v in W], p):
                L.append(W)
        inv[d] = L
    # chain counts: number of pairs U c V invariant with dims a<=b
    def ncont(a, b):
        return sum(1 for U in inv[a] for V in inv[b] if a == 0 or contains(V, U, p))
    cache = {}
    Y = {}
    for j1 in range(n + 1):
        for j2 in range(n + 1 - j1):
            j3 = n - j1 - j2
            # W3 = whole space; count W1 c W2
            a, b = j1, j1 + j2
            if (a, b) not in cache:
                cache[(a, b)] = ncont(a, b)
            Y[(j1, j2, j3)] = cache[(a, b)]
    return sigma, Y


def bare_sum(Y, q):
    # element a + b w with Fraction coefficients
    a = Fraction(0); b = Fraction(0)
    for (j1, j2, j3), y in Y.items():
        e = comb(j1, 2) + comb(j2, 2) + comb(j3, 2) - g(j1, j2, j3)
        assert e % 3 == 0
        c = Fraction(q) ** (e // 3) * y
        k = (j2 + 2 * j3) % 3
        if k == 0:
            a += c
        elif k == 1:
            b += c
        else:  # w^2 = -1 - w
            a -= c; b -= c
    return a, b


def report(name, T, m, p):
    s, Y = data(T, m, p)
    a, b = bare_sum(Y, p)
    ratio = (s / a) if (b == 0 and a != 0) else None
    print(f"{name}: q={p} m={m} sigma={s} bare_sum={a}+{b}w ratio={ratio} "
          f"printed_RHS={a * Fraction(p) ** (m * m - m)}+{b * Fraction(p) ** (m * m - m)}w",
          flush=True)
    return s, a, b


if __name__ == "__main__":
    # the explicit counterexamples
    report("diag(0,1,2)", [[0, 0, 0], [0, 1, 0], [0, 0, 2]], 1, 3)
    report("Jordan nilpotent J3", [[0, 1, 0], [0, 0, 1], [0, 0, 0]], 1, 2)
    report("Jordan nilpotent J3", [[0, 1, 0], [0, 0, 1], [0, 0, 0]], 1, 3)
    # all matrices, m=1, q=2
    bad = 0; ratios = set()
    for ent in itertools.product(range(2), repeat=9):
        T = [list(ent[0:3]), list(ent[3:6]), list(ent[6:9])]
        s, Y = data(T, 1, 2)
        a, b = bare_sum(Y, 2)
        assert b == 0
        if s != a * 1:
            bad += 1
        if a != 0:
            ratios.add(Fraction(s) / a)
        elif s != 0:
            ratios.add("inf")
    print("m=1 q=2 all 512 T: printed formula fails for", bad, "matrices; ratios", ratios)
    # m=2, q=2: regular nilpotent and random matrices
    J6 = [[1 if c == r + 1 else 0 for c in range(6)] for r in range(6)]
    report("Jordan nilpotent J6", J6, 2, 2)
    random.seed(1)
    for t in range(6):
        T = [[random.randrange(2) for _ in range(6)] for _ in range(6)]
        report(f"random#{t}", T, 2, 2)
