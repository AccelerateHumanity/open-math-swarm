"""Second, independent check of certificate.txt (arXiv:2511.08665, Question 4.3.6).

For each case (G, list of H) it computes the full coefficient matrix of the
H-chromatic symmetric functions in the monomial basis,
    [m_lambda] X_G^H = d_lambda(G,H) * r_1(lambda)! r_2(lambda)! ... * (|V(H)| - l(lambda))!,
exactly over the integers, and its rank over Q by fraction-free elimination.
Homomorphism counts by type are computed by a component-wise dynamic program
(occupancy vectors), not by enumerating maps: each component of G is processed
by backtracking over its vertices, with images of earlier vertices fixed.
Usage: python3 exact_check.py certificate.txt
"""
import sys
from collections import Counter
from math import factorial


def partitions(n, m=None):
    m = n if m is None else m
    if n == 0:
        yield ()
        return
    for a in range(min(n, m), 0, -1):
        for r in partitions(n - a, a):
            yield (a,) + r


def components(n, adj):
    seen, comps = set(), []
    for s in range(n):
        if s in seen:
            continue
        st, c = [s], []
        seen.add(s)
        while st:
            v = st.pop(); c.append(v)
            for w in adj[v]:
                if w not in seen:
                    seen.add(w); st.append(w)
        comps.append(sorted(c))
    return comps


def comp_occupancies(comp, adj, HA, k):
    """Counter: occupancy vector (tuple of length k) -> number of homs comp -> H."""
    order, pos = [], {}
    # BFS order so every vertex after the first has an earlier neighbour
    st = [comp[0]]; seen = {comp[0]}
    while st:
        v = st.pop(0); pos[v] = len(order); order.append(v)
        for w in sorted(adj[v]):
            if w not in seen:
                seen.add(w); st.append(w)
    back = [[pos[w] for w in adj[v] if w in pos and pos[w] <= pos[v]] for v in order]
    out = Counter(); img = [0] * len(order); occ = [0] * k

    def rec(i):
        if i == len(order):
            out[tuple(occ)] += 1
            return
        for h in range(k):
            ok = True
            for j in back[i]:
                hj = h if j == i else img[j]
                if not HA[hj][h]:
                    ok = False; break
            if ok:
                img[i] = h; occ[h] += 1
                rec(i + 1)
                occ[h] -= 1
    rec(0)
    return out


def conv(a, b):
    r = Counter()
    for x, cx in a.items():
        for y, cy in b.items():
            r[tuple(p + q for p, q in zip(x, y))] += cx * cy
    return r


def type_counts(n, gedges, k, hedges):
    adj = [set() for _ in range(n)]
    for a, b in gedges:
        adj[a].add(b); adj[b].add(a)
    HA = [[False] * k for _ in range(k)]
    for a, b in hedges:
        HA[a][b] = HA[b][a] = True
    tot = Counter({tuple([0] * k): 1})
    for c in components(n, adj):
        tot = conv(tot, comp_occupancies(c, adj, HA, k))
    d = Counter()
    for occ, x in tot.items():
        d[tuple(sorted((o for o in occ if o), reverse=True))] += x
    return d


def coeff_scale(lam, N):
    if len(lam) > N:
        return 0
    s = factorial(N - len(lam))
    for v, r in Counter(lam).items():
        s *= factorial(r)
    return s


def rank_Q(M):
    M = [row[:] for row in M]
    rk, cols = 0, len(M[0])
    for j in range(cols):
        p = next((i for i in range(rk, len(M)) if M[i][j]), None)
        if p is None:
            continue
        M[rk], M[p] = M[p], M[rk]
        for i in range(rk + 1, len(M)):
            if M[i][j]:
                a, b = M[rk][j], M[i][j]
                M[i] = [a * x - b * y for x, y in zip(M[i], M[rk])]
                g = 0
                for x in M[i]:
                    g = __import__("math").gcd(g, x)
                if g > 1:
                    M[i] = [x // g for x in M[i]]
        rk += 1
    return rk


def main(path):
    tok = list(map(int, open(path).read().split()))
    it = iter(tok)
    T = next(it)
    for _ in range(T):
        n = next(it); e = next(it)
        G = [(next(it), next(it)) for _ in range(e)]
        assert all(a != b for a, b in G)
        q = next(it)
        P = sorted(partitions(n), key=lambda l: (len(l), l))
        rows, sizes = [], []
        for _ in range(q):
            k = next(it); e = next(it)
            H = [(next(it), next(it)) for _ in range(e)]
            d = type_counts(n, G, k, H)
            rows.append([d.get(l, 0) * coeff_scale(l, k) for l in P])
            sizes.append(k)
        print("n=%d |P(n)|=%d rows=%d |V(H)| in [%d,%d] rank over Q of coefficient matrix = %d"
              % (n, len(P), q, min(sizes), max(sizes), rank_Q(rows)), flush=True)


if __name__ == "__main__":
    main(sys.argv[1])
