"""Independent recheck, from the definitions (bitmask code, written without using check.py).
A: the construction, every labelled isolate-free H on 2..5 vertices (two choices of f: min, max), plus random H on 6..9.
B: brute force 'only if' and which H occur: all graphs G on 2..5 vertices, all set partitions."""
import itertools, random
def gd(nb, S, full):
    # nb[v]: open neighbourhood; S dominates G and the complement
    for v in range(len(nb)):
        if not S >> v & 1:
            if not nb[v] & S: return False
            if not (full & ~nb[v] & ~(1 << v)) & S: return False
    return True
def host(n, E, pick):
    names = [(s, 'v', a) for s in (0, 1) for a in range(n)]
    N = [(i, j) for i in range(n) for j in range(n) if frozenset((i, j)) not in E]
    names += [(s, 'w', p) for s in (0, 1) for p in N]
    f = {p: pick([l for l in range(n) if l not in p and frozenset((l, p[0])) in E]) for p in N}
    def adj(x, y):
        if x[0] != y[0]: return False
        if x[1] == 'v' and y[1] == 'v': return x[2] != y[2]
        if x[1] == 'w' and y[1] == 'w': return False
        a, p = (x[2], y[2]) if x[1] == 'v' else (y[2], x[2])
        return a not in p
    nb = [sum(1 << k for k, y in enumerate(names) if adj(x, y)) for x in names]
    C = [0] * n
    for k, x in enumerate(names): C[x[2] if x[1] == 'v' else f[x[2]]] |= 1 << k
    return nb, C
def test(n, E, pick):
    nb, C = host(n, E, pick); full = (1 << len(nb)) - 1
    assert all(C) and sum(C) == full
    assert not any(gd(nb, c, full) for c in C)
    for a, b in itertools.combinations(range(n), 2):
        assert gd(nb, C[a] | C[b], full) == (frozenset((a, b)) in E), (n, E, a, b)
def isofree(n, E): return len(set().union(*E)) == n if E else False
for n in range(2, 6):
    P = [frozenset(p) for p in itertools.combinations(range(n), 2)]; c = 0
    for m in range(1 << len(P)):
        E = {p for k, p in enumerate(P) if m >> k & 1}
        if isofree(n, E):
            c += 1; test(n, E, min); test(n, E, max)
    print('A n', n, 'graphs', c, 'ok', flush=True)
random.seed(1); c = 0
while c < 400:
    n = random.randint(6, 9); q = random.random()
    E = {frozenset(p) for p in itertools.combinations(range(n), 2) if random.random() < q}
    if isofree(n, E): test(n, E, random.choice); c += 1
print('A random 6..9: 400 ok', flush=True)
def parts(n):
    def rec(v, cl):
        if v == n: yield tuple(cl); return
        for k in range(len(cl)): yield from rec(v + 1, cl[:k] + [cl[k] | 1 << v] + cl[k+1:])
        yield from rec(v + 1, cl + [1 << v])
    yield from rec(0, [])
for n in range(1, 6):
    P = list(itertools.combinations(range(n), 2)); pp = list(parts(n)); tot = 0; seen = set()
    for m in range(1 << len(P)):
        nb = [0] * n
        for k, (a, b) in enumerate(P):
            if m >> k & 1: nb[a] |= 1 << b; nb[b] |= 1 << a
        full = (1 << n) - 1; g = [gd(nb, S, full) for S in range(1 << n)]
        for c in pp:
            if any(g[x] for x in c): continue
            r = len(c); H = [(a, b) for a, b in itertools.combinations(range(r), 2) if g[c[a] | c[b]]]
            if len({x for e in H for x in e}) < r: continue
            tot += 1; assert r >= 2
            d = [sum(x in e for e in H) for x in range(r)]; seen.add((r, tuple(sorted(d))))
    print('B |G|', n, 'gc-partitions', tot, 'GCG (order, degrees)', sorted(seen), flush=True)
