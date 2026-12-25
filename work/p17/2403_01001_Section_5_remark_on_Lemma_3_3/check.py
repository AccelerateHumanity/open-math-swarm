"""Exact burning numbers by breadth-first search over sets of burned vertices (valid sequences only).
Checks H_t = t copies of P_4 plus one isolated vertex, b(P_{m^2}+K_1) = m+1, and, over all
simple graphs on n <= 5 labelled vertices with exactly one isolated vertex and k >= 2 components, which
violate b(H) <= sum b(G_i) - k + 1, and that b(H) <= sum b(G_i) - k + 2 always holds."""
from itertools import combinations
def burn(V, E):
    V = frozenset(V); L = {frozenset()}; r = 0
    while V not in L:
        r += 1; N = set()
        for F in L:
            S = set(F)
            for e in E:
                rest = [v for v in e if v not in F]
                if len(e) > 1 and len(rest) == 1: S.add(rest[0])
            for x in V - F: N.add(frozenset(S | {x}))
        L = N
    return r
def comps(V, E):
    V = set(V); out = []
    while V:
        C = {min(V)}
        while True:
            D = C | {v for e in E if set(e) & C for v in e}
            if D == C: break
            C = D
        out.append(C); V -= C
    return out
def data(V, E):
    Cs = comps(V, E)
    s = sum(burn(C, [e for e in E if set(e) <= C]) for C in Cs)
    return burn(V, E), s - len(Cs) + 1
if __name__ == "__main__":
    for t in (1, 2, 3):
        E = [(4*i+j, 4*i+j+1) for i in range(t) for j in range(3)]
        print("t P4 + K1, t =", t, "(b, bound) =", data(range(4*t+1), E))
    for m in (2, 3):
        print("P_{m^2} + K1, m =", m, data(range(m*m+1), [(i, i+1) for i in range(m*m-1)]))
    for n in range(2, 6):
        for label, sizes in (("graphs", (2,)),) + ((("hypergraphs, edge sizes >= 2", tuple(range(2, n))),) if n <= 5 else ()):
            al = [c for k in sizes for c in combinations(range(n-1), k)]
            tot = bad = worst = 0; ex = None
            for m in range(1 << len(al)):
                E = [al[i] for i in range(len(al)) if m >> i & 1]
                if len({v for e in E for v in e}) != n-1: continue
                tot += 1; b, B = data(range(n), E)
                worst = max(worst, b - B)
                if b > B:
                    bad += 1
                    if ex is None or len(E) < len(ex): ex = E
            print("n =", n, label, "| cases", tot, "violations", bad, "max excess", worst, "example", ex)
