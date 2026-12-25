"""Independent recheck of the certificate in solution.lean (review, part PROOF).
Takes only E_n (offsets of G) and (partition, M) from the Lean file; recounts everything.
Counts homs of ALL types (not only surjective ones), component by component, by a frontier DP on
exponent vectors; compares with the d-lists; checks A.D = delta I; exact rank of the full matrix
[m_lam]X_G^{H_mu}, whose entries use the raw stabiliser count; brute-force test of the definition."""
import re, itertools, math, random, sys
from collections import Counter, defaultdict
from fractions import Fraction
src = open('/home/user/open-math-swarm/work/p11/2511_08665_Question_4_3_6/solution.lean').read()

def parts(n, mx=None):
    mx = n if mx is None else mx
    if n == 0: yield (); return
    for a in range(min(n, mx), 0, -1):
        for r in parts(n - a, a): yield (a,) + r

def homvec(n, edges, k, adj):
    """dict exponent vector -> number of homs"""
    nb = defaultdict(set)
    for u, v in edges: nb[u].add(v); nb[v].add(u)
    seen = set(); total = {(0,) * k: 1}
    for s in range(n):
        if s in seen: continue
        order = [s]; seen.add(s)
        for x in order:
            for y in sorted(nb[x]):
                if y not in seen: seen.add(y); order.append(y)
        st = {((), (0,) * k): 1}; front = []
        for i, v in enumerate(order):
            later = set(order[i + 1:])
            newfront = [u for u in front + [v] if nb[u] & later]
            ns = defaultdict(int)
            for (im, e), c in st.items():
                m = dict(zip(front, im))
                for w in range(k):
                    if all(adj[m[u]][w] for u in nb[v] if u in m):
                        m[v] = w
                        ns[tuple(m[u] for u in newfront), e[:w] + (e[w] + 1,) + e[w + 1:]] += c
                m.pop(v, None)
            # earlier neighbours of v must still be in the frontier
            assert all(u in front for u in nb[v] if u in order[:i])
            st, front = ns, newfront
        comp = {e: c for (_, e), c in st.items()}
        new = defaultdict(int)
        for a, x in total.items():
            for b, y in comp.items(): new[tuple(p + q for p, q in zip(a, b))] += x * y
        total = new
    return total

def typ(e): return tuple(sorted((x for x in e if x), reverse=True))

def rank(M):
    M = [[Fraction(x) for x in r] for r in M]; r = 0
    for c in range(len(M[0])):
        p = next((i for i in range(r, len(M)) if M[i][c]), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        for i in range(r + 1, len(M)):
            if M[i][c]:
                f = M[i][c] / M[r][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
    return r

def stab(lam, N):
    return math.prod(math.factorial(c) for c in Counter(lam + (0,) * (N - len(lam))).values())

# definition test: coefficient from all labellings and all maps equals d*stab, and is the same at
# every rearrangement of the exponent vector
random.seed(5); tested = 0
for _ in range(60):
    n = random.randint(2, 5); N = random.randint(1, 4)
    ed = [e for e in itertools.combinations(range(n), 2) if random.random() < .5]
    adj = [[0] * N for _ in range(N)]
    for a in range(N):
        for b in range(a, N): adj[a][b] = adj[b][a] = int(random.random() < .6)
    poly = Counter(); hc = Counter()
    for f in itertools.product(range(N), repeat=n):
        if all(adj[f[u]][f[v]] for u, v in ed):
            hc[typ([f.count(w) for w in range(N)])] += 1
            for phi in itertools.permutations(range(N)):
                e = [0] * N
                for v in range(n): e[phi[f[v]]] += 1
                poly[tuple(e)] += 1
    mine = Counter()
    for e, c in homvec(n, ed, N, adj).items(): mine[typ(e)] += c
    assert +mine == +hc
    for lam in parts(n):
        if len(lam) <= N:
            for e in set(itertools.permutations(lam + (0,) * (N - len(lam)))):
                assert poly[e] == hc[lam] * stab(lam, N); tested += 1
print('definition test: coefficients compared', tested)

for n in (8, 9, 10, 11):
    Es = eval(re.search(r'def E%d : List \(List ℕ\) := (.*)' % n, src).group(1))
    assert len(Es) == n
    edges = sorted((v - 1 - d, v) for v in range(n) for d in Es[v])
    assert all(0 <= u < v for u, v in edges)
    P = sorted(parts(n), key=lambda p: (len(p), p)); full = []; seenp = []; maxd = 0; nonsurj = 0
    for k in range(1, n + 1):
        body = re.search(r'def B%d_%d : List Row :=\n(.*?)\n\n' % (n, k), src, re.S).group(1)
        delta = int(re.search(r'theorem block%d_%d :.*?B%d_%d (\(?-?\d+\)?) where' % (n, k, n, k), src, re.S).group(1).strip('()'))
        rows = eval(body.replace('⟨', '(').replace('⟩', ')'))
        Pk = [tuple(r[0]) for r in rows]
        assert sorted(Pk) == sorted(p for p in P if len(p) == k)
        D = []; A = []
        for p, M, d, a in rows:
            bit = lambda x, y: M >> (16 * x + y) & 1
            adj = [[bit(x, y) for y in range(k)] for x in range(k)]
            assert all(adj[x][y] == adj[y][x] for x in range(k) for y in range(k))
            assert M == sum(adj[x][y] << (16 * x + y) for x in range(k) for y in range(k))
            cnt = Counter()
            for e, c in homvec(n, edges, k, adj).items(): cnt[typ(e)] += c
            assert all(len(t) <= k for t in cnt)
            assert [cnt[q] for q in Pk] == d, (n, k, p)
            D.append(d); A.append(a); seenp.append(tuple(p)); maxd = max(maxd, *d)
            full.append([cnt[q] * stab(q, k) if len(q) <= k else 0 for q in P])
        m = len(rows)
        for j in range(m):
            for jj in range(m):
                assert sum(A[i][j] * D[i][jj] for i in range(m)) == (delta if j == jj else 0)
        assert delta != 0
    assert len(set(seenp)) == len(P)
    print('n', n, 'edges', ' '.join('%d-%d' % e for e in edges), 'p(n)', len(P), 'max surjective count', maxd,
          'rank of full coefficient matrix', rank(full), flush=True)
print('all assertions passed')
