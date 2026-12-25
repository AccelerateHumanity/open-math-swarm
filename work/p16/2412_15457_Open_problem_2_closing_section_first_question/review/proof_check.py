"""Independent check, by the reviewer of the proof, of arXiv:2412.15457, open problem 2, first question.
(a) brute force (no use of the proof): every (n-1)-tuple of spanning arborescences for n <= 4
    has a properly out-coloured spanning arborescence in its union;
(b) the construction exactly as in solution.lean (set P of colour-i ancestors of the root of F in T),
    with every intermediate claim asserted: all tuples for n <= 4, random tuples for n <= 14."""
import itertools, random
def is_arb(par, S):                      # par: v -> (u, c); return root or None
    roots = [v for v in S if v not in par]
    if len(roots) != 1 or any(v not in S or par[v][0] not in S for v in par): return None
    for v in S:
        k = 0
        while v in par:
            v = par[v][0]; k += 1
            if k > len(S): return None
    return roots[0]
def out_ok(par):
    t = list(par.values()); return len(set(t)) == len(t)
def all_arbs(n):
    r = []
    for p in itertools.product(range(n), repeat=n):   # p[v]==v marks the root
        par = {v: (p[v], 0) for v in range(n) if p[v] != v}
        if len(par) == n-1 and is_arb(par, set(range(n))) is not None: r.append(p)
    return r
def brute(A, n):
    for r in range(n):
        vs = [v for v in range(n) if v != r]
        ch = [{(p[v], c) for c, p in enumerate(A) if p[v] != v} for v in vs]
        for t in itertools.product(*ch):
            if len(set(t)) == n-1 and is_arb(dict(zip(vs, t)), set(range(n))) is not None: return True
    return False
def build(A, S, K, rnd):
    """A[c]: parent map v -> u on S (root absent). Returns a parent map v -> (u, c)."""
    assert len(K) >= len(S)-1
    for c in K: assert is_arb({v: (u, c) for v, u in A[c].items()}, S) is not None
    T = {rnd.choice(sorted(S))}; F = {}
    while True:                          # inclusion-maximal extension
        used = {c for _, c in F.values()}
        c_ = [(u, v, c) for c in K if c not in used for v, u in A[c].items() if u in T and v not in T]
        if not c_: break
        u, v, c = rnd.choice(c_); F[v] = (u, c); T.add(v)
    if T == S: return F, 0
    R = S-T; U = [c for c in K if c not in used]
    assert len(U) >= len(R)
    r, = [v for v in T if v not in F]
    i = rnd.choice(U)
    B = {c: {v: u for v, u in A[c].items() if v in R and u in R} for c in U if c != i}
    F1, d = build(B, R, [c for c in U if c != i], rnd)
    P = set(); x = r
    while x is not None:
        if x in T: P.add(x)
        x = A[i].get(x)
    H = dict(F1)
    for v in T:
        H[v] = (A[i][v], i) if v in P else F[v]   # A[i][v] must exist: root of A_i outside T
    return H, d+1
def check(A, n, rnd):
    H, d = build({c: {v: p[v] for v in range(n) if p[v] != v} for c, p in enumerate(A)}, set(range(n)), list(range(n-1)), rnd)
    assert is_arb(H, set(range(n))) is not None and out_ok(H)
    assert all(A[c][v] == u and u != v for v, (u, c) in H.items())
    return d
def rand_arb(n, rnd, w):
    o = list(range(n)); rnd.shuffle(o); p = [0]*n; p[o[0]] = o[0]
    for k in range(1, n): p[o[k]] = o[rnd.randrange(max(0, k-w), k)]
    return tuple(p)
rnd = random.Random(1)
for n in range(1, 5):
    L = all_arbs(n); assert len(L) == n**(n-1)
    m = 0; D = {}
    for A in itertools.product(L, repeat=n-1):
        assert brute(A, n); d = check(A, n, rnd); D[d] = D.get(d, 0)+1; m += 1
    print("n =", n, "tuples:", m, "all have one; recursion depths:", D)
D = {}
for _ in range(100000):
    n = rnd.randint(5, 14); pool = [rand_arb(n, rnd, rnd.choice([1, 2, n])) for _ in range(rnd.choice([1, 2, 3, n]))]
    d = check([rnd.choice(pool) for _ in range(n-1)], n, rnd); D[d] = D.get(d, 0)+1
print("random 5 <= n <= 14: 100000 passed; recursion depths:", dict(sorted(D.items())))
