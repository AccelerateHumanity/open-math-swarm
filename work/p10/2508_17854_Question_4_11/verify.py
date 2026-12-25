"""Verification for Question 4.11 of arXiv:2508.17854.
Part 1: the 10-vertex example. Part 2: the general construction, for several (n,k,m).
Part 3: exhaustive sanity check of the positive half on few vertices."""
from itertools import combinations, product, permutations
from math import comb

def alpha(F, k):
    return len({s for f in F for s in combinations(sorted(f), k+1)})

def circuit_free(F, m):
    """no (m,n)-circuit sequence <=> the incidence graph (facets / m-simplices) is a forest"""
    par = {}
    def find(x):
        par.setdefault(x, x)
        while par[x] != x:
            par[x] = par[par[x]]; x = par[x]
        return x
    for i, f in enumerate(F):
        for s in combinations(sorted(f), m+1):
            a, b = find(('f', i)), find(s)
            if a == b: return False
            par[a] = b
    return True

def is_tree(F):
    """(n-1,n)-tree test from the definition (greedy: a facet can be added when its
    attachment is one (n-1)-simplex).  All start facets and all orders for small t."""
    F = [frozenset(f) for f in F]; n = len(F[0])-1
    def ok(done, f):
        inter = [f & g for g in done]
        top = {i for i in inter if len(i) == n}
        return len(top) == 1 and all(i <= next(iter(top)) for i in inter)
    seen = set()
    def rec(done):
        if len(done) == len(F): return True
        if done in seen: return False
        seen.add(done)
        return any(rec(done | {f}) for f in F if f not in done and ok(done, f))
    return any(rec(frozenset([f])) for f in F)

def hyp(F, k):
    n = len(F[0])-1; p = alpha(F, 0)
    return len(F) == p-n and alpha(F, k) == (p-n)*comb(n, k)+comb(n, k+1)

print("Part 1")
F = [tuple(s) for s in "xyap xybp xybq xyqc xabc yabc xuvw".split()]
print([alpha(F, i) for i in range(4)], "hyp k=1:", hyp(F, 1),
      "circuit-free m=0,1,2:", [circuit_free(F, m) for m in range(3)], "tree:", is_tree(F))
assert hyp(F, 1) and circuit_free(F, 2) and not is_tree(F)

def prime(q): return q > 1 and all(q % d for d in range(2, int(q**.5)+1))

def parameters(n, k):
    C, B = comb(n, k), comb(n, k+1)
    q = n+1
    while True:
        if prime(q):
            Q = q**(k+1)
            for j in range(0, (q**(k+2)-Q)//B+1):
                t0 = Q+j*B; M = C*j+1-Q; f = t0-(n+1)*q+n
                if M >= 0 and (n-k)*M <= f <= n*M: return q, j, t0, M, f
        q += 1

def build(n, k):
    q, j, t0, M, f = parameters(n, k)
    base = []
    for c in product(range(q), repeat=k+2):        # c[0] = leading coefficient
        if len(base) == t0: break
        v = []
        for x in range(n+1):
            y = 0
            for a in c: y = (y*x+a) % q
            v.append((0, x, y))
        base.append(tuple(v))
    size = [k]*M; extra = f-(n-k)*M                  # sum of n-s_i must be f
    for i in range(M):
        d = min(k, extra); size[i] -= d; extra -= d
    assert extra == 0
    F = list(base)
    for i, s in enumerate(size):
        F.append(base[0][:s]+tuple((1, i, z) for z in range(n+1-s)))
    return F, (q, j, t0, M)

print("Part 2")
for n, k in [(3,1),(4,1),(4,2),(5,1),(5,2)]:
    F, par = build(n, k)
    assert len(set(F)) == len(F) and hyp(F, k)
    cf = [m for m in range(n) if circuit_free(F, m)]
    assert cf == list(range(k+1, n))
    print("n,k =", (n, k), "(q,j,t0,M) =", par, "p =", alpha(F, 0), "facets =", len(F), "circuit-free m:", cf)
for n in range(3, 9):
    for k in range(1, n-1): parameters(n, k)

print("Part 3")
for n, p in [(2,4),(2,5),(3,5),(3,6),(4,6),(4,7)]:
    allf = list(combinations(range(p), n+1)); cnt = 0; bad = []
    for F in combinations(allf, p-n):
        if alpha(F, 0) != p: continue
        for k in range(1, n):
            if hyp(F, k):
                for m in range(0, k+1):
                    if circuit_free(F, m):
                        cnt += 1
                        if not is_tree(F): bad.append((F, k, m))
    print((n, p), "instances with k>=m:", cnt, "failures:", len(bad)); assert not bad
