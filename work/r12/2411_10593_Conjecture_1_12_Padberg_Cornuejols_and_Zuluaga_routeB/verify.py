"""Checks for the write-up.
1. The exchange table in the proof of Theorem 1.
2. Random H4-free sign matrices with random positive weights: every shortest signed tour has all
   2x2 minors of L in {0,+-1}.
3. Random almost TU matrices A: B = 2A^-1 has +-1 entries and is H4-free, L = H A^-1 for every shortest
   tour is integral with 2x2 minors in {0,+-1}, LA is an unbalanced hole; also counts how many L are TU."""
import itertools as it, random
import numpy as np
random.seed(5)
for x, y, z, t in it.product((1, -1), repeat=4):
    c = lambda a, b: int(a != b)
    cur = c(x, y) + c(z, t); A = c(x, z) + c(y, t); B = c(x, -z) + c(-y, t)
    u = tuple(x * v for v in (x, y, z, t))
    want = {(1, 1, 1, 1): (0, 0, 2), (1, 1, -1, -1): (0, 2, 0), (1, -1, 1, -1): (2, 0, 2),
            (1, -1, -1, 1): (2, 2, 0)}.get(u, (1, 1, 1))
    assert (cur, A, B) == want


def h4(k, cols):
    for q in it.combinations(range(k), 4):
        P = set()
        for c in cols:
            v = [c[i] for i in q]
            P.add(tuple(a * v[0] for a in v))
        for s in (1, -1):
            if all(p in P for p in it.product((1, -1), repeat=4) if p[0] == 1 and p[0] * p[1] * p[2] * p[3] == s):
                return True
    return False


def tours(k):
    for p in it.permutations(range(1, k)):
        if k > 2 and p[0] > p[-1]:
            continue
        for s in it.product((1, -1), repeat=k - 1):
            yield (0,) + p, (1,) + s


def Lof(R, p, s):
    k = len(p); V = [s[i] * R[p[i]] for i in range(k)] + [-R[0]]
    return np.array([(V[i] - V[i + 1]) // 2 for i in range(k)])


def good2(L):
    return abs(L).max() < 2 and all(abs(L[a, i] * L[b, j] - L[a, j] * L[b, i]) < 2
               for a, b in it.combinations(range(L.shape[0]), 2) for i, j in it.combinations(range(L.shape[1]), 2))


def shortest(R, w):
    best = None; S = []
    for p, s in tours(len(R)):
        L = Lof(R, p, s); c = int((abs(L) * w).sum())
        if best is None or c < best:
            best = c; S = []
        if c == best:
            S.append(L)
    return S


n = 0
for k in (4, 5):
    for _ in range(25 if k == 5 else 60):
        cols = []
        for v in random.sample(list(it.product((1, -1), repeat=k - 1)), 2 ** (k - 1)):
            if not h4(k, cols + [(1,) + v]):
                cols.append((1,) + v)
        cols = random.sample(cols, random.randint(3, len(cols)))
        R = np.array(cols).T; w = np.array([random.randint(1, 9) for _ in cols])
        for L in shortest(R, w):
            assert good2(L); n += 1
print("H4-free systems: shortest tours checked", n)


def tu(M, proper=False):
    m = len(M)
    return all(abs(round(np.linalg.det(M[np.ix_(r, c)]))) < 2 for t in range(1, m if proper else m + 1)
               for r in it.combinations(range(m), t) for c in it.combinations(range(m), t))


seen = tot = good = 0
while seen < 25:
    k = random.choice((4, 5))
    M = np.array([[random.choice((0, 1, -1)) for _ in range(k)] for _ in range(k)])
    if (abs(M).sum(0) % 2).any() or (abs(M).sum(1) % 2).any() or abs(round(np.linalg.det(M))) != 2 or not tu(M, True):
        continue
    B = np.rint(2 * np.linalg.inv(M)).astype(int)
    assert (abs(B) == 1).all() and not h4(k, [tuple(c) for c in B.T])
    for L in shortest(B, np.ones(k, int)):
        H = L @ M
        assert good2(L) and abs(round(np.linalg.det(L))) == 1 and set(H.flat) <= {0, 1, -1}
        assert ((H != 0).sum(0) == 2).all() and ((H != 0).sum(1) == 2).all() and H.sum() % 4 == 2
        tot += 1; good += tu(L)
    seen += 1
print("almost TU matrices", seen, "shortest tours", tot, "of which L is TU", good)
