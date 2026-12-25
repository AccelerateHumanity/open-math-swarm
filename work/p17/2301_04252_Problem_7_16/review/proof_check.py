"""Independent check of the construction: a ~_k b iff a ~n b, or C_k(a), C_k(b) and a^k ~n b^k,
where C_k(a) means a^k = a^(k+1) and a^(k-1) != a^k (k >= 2)."""
import itertools

def semigroups(n):
    """All labelled associative tables of order n, by backtracking."""
    R = range(n); cells = [(i, j) for i in R for j in R]; t = [[-1]*n for _ in R]; trip = list(itertools.product(R, repeat=3))
    def ok():
        for a, b, c in trip:
            ab, bc = t[a][b], t[b][c]
            if ab >= 0 and bc >= 0:
                l, r = t[ab][c], t[a][bc]
                if l >= 0 and r >= 0 and l != r: return False
        return True
    def rec(i):
        if i == len(cells):
            yield [row[:] for row in t]; return
        x, y = cells[i]
        for v in R:
            t[x][y] = v
            if ok(): yield from rec(i+1)
        t[x][y] = -1
    return rec(0)

def natural(t):
    """(1.8) in S, plus equality: the form used in the Lean file."""
    n = len(t); R = range(n)
    return {(a, b) for a in R for b in R if a == b or any(
        t[a][g] == t[g][b] and t[b][h] == t[h][a] and t[t[h][a]][g] == b and t[t[g][b]][h] == a
        for g in R for h in R)}

def natural_S1(t):
    """(1.8) with S^1 as in the paper: S^1 = S if S has an identity, else an identity is adjoined."""
    n = len(t); R = range(n)
    if any(all(t[e][x] == x == t[x][e] for x in R) for e in R): u = t
    else: u = [t[i] + [i] for i in R] + [list(range(n+1))]
    m = range(len(u))
    return {(a, b) for a in R for b in R if any(
        u[a][g] == u[g][b] and u[b][h] == u[h][a] and u[u[h][a]][g] == b and u[u[g][b]][h] == a
        for g in m for h in m)}

def rels(t, ks):
    n = len(t); N = natural(t); K = max(ks)+1; P = []
    for a in range(n):
        p = [None, a]
        for _ in range(K-1): p.append(t[p[-1]][a])
        P.append(p)
    C = lambda k, a: P[a][k] == P[a][k+1] and P[a][k-1] != P[a][k]
    return N, {k: {(a, b) for a in range(n) for b in range(n)
        if (a, b) in N or (C(k, a) and C(k, b) and (P[a][k], P[b][k]) in N)} for k in ks}

def equiv(r, n):
    s = {}
    for a, b in r: s.setdefault(a, set()).add(b)
    return all(a in s.get(a, ()) for a in range(n)) and all((b, a) in r for a, b in r) and all(s[b] <= s[a] for a, b in r)

def is_group(t):
    n = len(t)
    return all(len(set(r)) == n for r in t) and all(len({t[i][j] for i in range(n)}) == n for j in range(n))

for n in range(1, 5):
    count = strict = 0
    for t in semigroups(n):
        count += 1
        N, r = rels(t, (2, 3, 4, 5))
        assert N == natural_S1(t)
        for k in r:
            assert equiv(r[k], n)
            strict += r[k] != N
            if is_group(t): assert r[k] == N
    print(f"order {n}: {count} associative tables, all relations are equivalences, ~n form agrees; {strict} pairs (S,k) with ~_k != ~n")

# groups: S3, D4, Q8 is covered by general argument; test S3 and S4
for d in (3, 4):
    G = list(itertools.permutations(range(d))); ix = {g: i for i, g in enumerate(G)}
    mul = lambda p, q: tuple(p[q[i]] for i in range(d))
    t = [[ix[mul(p, q)] for q in G] for p in G]
    inv = [next(j for j in range(len(G)) if G[t[i][j]] == tuple(range(d))) for i in range(len(G))]
    conj = {(a, t[t[g][a]][inv[g]]) for a in range(len(G)) for g in range(len(G))}
    N, r = rels(t, range(2, 7)); assert all(x == conj for x in r.values())
    print(f"S{d}: ~_k is group conjugacy for k = 2..6")

for m in range(2, 6):
    q = 3**m; t = [[i*j % q for j in range(q)] for i in range(q)] if m < 5 else None
    # for all m: evaluate the pair (3,-3) directly, using ~n = equality (checked in full for m <= 3)
    if m <= 3:
        N, r = rels(t, range(2, 9)); assert N == {(a, a) for a in range(q)}
        assert [k for k in r if (3, q-3) in r[k]] == [m]
for m in range(2, 40):
    q = 3**m; p = lambda a, i: pow(a, i, q); C = lambda k, a: p(a, k) == p(a, k+1) and p(a, k-1) != p(a, k)
    assert (3+3) % q != 0
    assert [k for k in range(2, 60) if C(k, 3) and C(k, q-3) and p(3, k) == p(q-3, k)] == [m]
print("Z/3^m: 3 ~_k -3 exactly for k = m (full relation m = 2, 3; the pair for m = 2..39, k = 2..59)")
