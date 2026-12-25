"""Meaning check for Conjecture 4.1 of arXiv:2608.14987, independent of the Lean file and of phi_G.
From the paper's definitions: for every graph on 1..5 vertices (up to isomorphism), every root v and every
g in aut_v(G), compare the trace of g on Slim_G (in C[x_w : w in V], variables permuted)
with the number of G-parking functions fixed by g (trace on Park_G).  Traces mod p = 1000003, as residues;
the dimensions are far below p, so for g the congruence is compared degree by degree."""
import itertools
from networkx.generators.atlas import graph_atlas_g
P = 1000003
def mul(p, i, j):
    r = {}
    for m, c in p.items():
        for k, s in ((i, 1), (j, -1)):
            q = m[:k] + (m[k]+1,) + m[k+1:]
            r[q] = (r.get(q, 0) + s*c) % P
    return {k: c for k, c in r.items() if c}
def connected(n, E):
    seen, st = {0}, [0]
    while st:
        a = st.pop()
        for e in E:
            if a in e:
                b = e[0] + e[1] - a
                if b not in seen: seen.add(b); st.append(b)
    return len(seen) == n
def reduce(v, piv, coords=None):
    v = dict(v)
    for k, row in piv:                    # rows fully ordered by insertion, each with pivot k
        c = v.get(k, 0)
        if c:
            if coords is not None: coords.append(c)
            for a, b in row.items():
                x = (v.get(a, 0) - c*b) % P
                if x: v[a] = x
                else: v.pop(a, None)
        elif coords is not None: coords.append(0)
    return v
graphs = checks = nontriv = 0
for G in graph_atlas_g():
    n = G.number_of_nodes()
    if not 1 <= n <= 5: continue
    E = [tuple(sorted(e)) for e in G.edges()]; ES = set(E)
    bydeg = {}
    for r in range(len(E)+1):
        piv = bydeg.setdefault(r, [])
        for H in itertools.combinations(E, r):
            if not connected(n, [e for e in E if e not in H]): continue
            p = {(0,)*n: 1}
            for e in H: p = mul(p, *e)
            w = reduce(p, piv)
            if w:
                k = max(w); i = pow(w[k], -1, P)
                piv.append((k, {a: b*i % P for a, b in w.items()}))
    auts = [g for g in itertools.permutations(range(n))
            if all(tuple(sorted((g[a], g[b]))) in ES for a, b in E)]
    deg = [sum(a in e for e in E) for a in range(n)]
    tr = {}
    for g in auts:
        inv = [g.index(i) for i in range(n)]
        for r, piv in bydeg.items():
            t = 0
            for idx, (k, row) in enumerate(piv):
                img = {tuple(m[inv[i]] for i in range(n)): c for m, c in row.items()}
                co = []; rest = reduce(img, piv, co)
                assert not rest           # Slim_G is aut(G)-stable
                t += co[idx]
            tr[g, r] = t % P
    for v in range(n):
        O = [a for a in range(n) if a != v]
        subs = [S for k in range(1, n) for S in itertools.combinations(O, k)]
        d = {S: [sum((s in e) and (e[0]+e[1]-s not in S) for e in E) for s in S] for S in subs}
        PF = []
        for t in itertools.product(*[range(deg[a]+1) for a in O]):
            a = [0]*n
            for o, x in zip(O, t): a[o] = x
            if all(any(a[s] < q for s, q in zip(S, d[S])) for S in subs): PF.append(tuple(a))
        for g in auts:
            if g[v] != v: continue
            for r in bydeg:
                fix = sum(sum(a) == r and all(a[g[i]] == a[i] for i in range(n)) for a in PF)
                assert tr[g, r] == fix % P, (E, v, g, r, tr[g, r], fix)
            checks += 1; nontriv += g != tuple(range(n))
    graphs += 1
print("graphs", graphs, "(G,v,g) checked", checks, "with g != 1:", nontriv, "all characters agree")
