"""Independent recheck (standard library only) of the arcs as written in solution.lean,
and of the family G(m,c,t) of the write-up. All cycles are enumerated by plain DFS."""
import itertools

def cycles(n, adj):
    out = [[w for w in range(n) if adj(u, w)] for u in range(n)]
    for s in range(n):                      # s = least vertex of the cycle
        path, seen = [s], {s}
        def rec():
            for w in out[path[-1]]:
                if w == s:
                    yield tuple(path)
                elif w > s and w not in seen:
                    path.append(w); seen.add(w)
                    yield from rec()
                    seen.discard(w); path.pop()
        yield from rec()

def semi(n, adj):
    return min(min(sum(adj(v, w) for w in range(n)), sum(adj(w, v) for w in range(n))) for v in range(n))

def strong(n, adj, S=()):
    V = [v for v in range(n) if v not in S]
    for f in (adj, lambda a, b: adj(b, a)):
        seen, st = {V[0]}, [V[0]]
        while st:
            u = st.pop()
            for w in V:
                if w not in seen and f(u, w): seen.add(w); st.append(w)
        if len(seen) < len(V): return False
    return True

def conn(n, adj):
    for c in range(n):
        if any(not strong(n, adj, S) for S in itertools.combinations(range(n), c)): return c
    return n - 1

a9 = lambda u, w: u != w and ((u <= 3 and w <= 4) or (4 <= u and 5 <= w))
a12 = lambda u, w: u != w and ((u <= 4 and w <= 6) or (5 <= u and 7 <= w) or (u == 7 and w == 0))

assert not any(a9(v, v) for v in range(9)) and semi(9, a9) == 3
cs = list(cycles(9, a9))
print("G9: semidegree 3, cycles", len(cs), "through 4:", sum(4 in c for c in cs), "strong:", strong(9, a9))

assert not any(a12(v, v) for v in range(12)) and semi(12, a12) == 4 and strong(12, a12)
tot = through = 0
for c in cycles(12, a12):
    tot += 1
    mid = (5 in c) + (6 in c)
    back = any(c[i] == 7 and c[(i + 1) % len(c)] == 0 for i in range(len(c)))
    assert mid == back
    through += mid
print("G12: semidegree 4, strong, cycles", tot, "through 5 or 6:", through, "- each has exactly one of them and the arc (7,0)")

def G(m, c, t):
    a, n = m + 1, 2 * m + 2 + t
    def adj(u, w):
        if u == w: return False
        U, W = (0 if x < a else 1 if x < a + t else 2 for x in (u, w))
        if U == W: return U != 1
        return (U, W) in ((0, 1), (1, 2)) or (U == 2 and W == 0 and w < c and u == a + t + w)
    return n, adj
for m, c, t in [(1,1,2),(2,1,2),(2,2,3),(3,1,2),(2,0,1)]:
    n, adj = G(m, c, t)
    for cy in cycles(n, adj):
        mid = sum(m + 1 <= v < m + 1 + t for v in cy)
        assert mid == sum(cy[i-1] >= m + 1 + t and cy[i] <= m for i in range(len(cy)))
print("Lemma holds on all cycles of small G(m,c,t)")
cnt = 0
for k in range(3, 8):
    for c in range(0, 4):
        m = next(m for m in range(1, 99) if m >= c and (k - 2) * m >= c + 3)
        n, adj = G(m, c, c + 1)
        assert semi(n, adj) == m and k * m >= n and conn(n, adj) == c
        cnt += 1
print("Theorem 2 parameters:", cnt, "cases, semidegree m >= n/k, connectivity exactly c")
