"""Independent recheck (reviewer PROOF) for Conjecture 3.1 of arXiv:2312.07716.
B(P) = {s in S_n : s(a)<s(b) whenever a <_P b}, permutations as tuples of values 0..n-1.
A: for n<=7, apply all 8 symmetries to every B(P), look the image up among the B(Q), compare with the orbit of P.
B: B(P) determines P (n<=7).
C: crossing lemma, every sorted s and every m,z (n<=6).
D: Lemma 2 with t=k+1 (n>=5; highs in odd-numbered places) or t=k (dual), 1-based (n=5,6,7)."""
from itertools import permutations
from math import factorial
def poset(l, up):
    return frozenset((l[i], l[i+1]) if (i % 2 == 0) == up else (l[i+1], l[i]) for i in range(len(l)-1))
for n in range(1, 8):
    S = list(permutations(range(n)))
    # base posets on the path 0,1,..; B(P) for a relabelled path is obtained by relabelling positions
    base = {up: [s for s in S if all(s[a] < s[b] for a, b in poset(range(n), up))] for up in (True, False)}
    Z = {}
    for l in S:
        inv = [0]*n
        for i, x in enumerate(l): inv[x] = i
        for up in (True, False):
            r = poset(l, up)
            if r not in Z:
                # s(l_i) = b(i), so s(x) = b(inv[x])
                Z[r] = (l, up, frozenset(tuple(b[i] for i in inv) for b in base[up]))
    look = {}
    for r, (_, _, B) in Z.items():
        look.setdefault(B, []).append(r)
    injective = all(len(v) == 1 for v in look.values())
    rev = lambda s: s[::-1]
    com = lambda s: tuple(n-1-x for x in s)
    def inverse(s):
        v = [0]*n
        for i, x in enumerate(s): v[x] = i
        return tuple(v)
    bad = invhits = 0
    for r, (_, _, B) in Z.items():
        c = frozenset((n-1-a, n-1-b) for a, b in r)
        orbit = {r, c, frozenset((b, a) for a, b in r), frozenset((b, a) for a, b in c)}
        cur = B
        I = frozenset(map(inverse, B))
        if I in look: invhits += 1
        for start in (B, I):
            R = frozenset(map(rev, start))
            for im in (start, R, frozenset(map(com, start)), frozenset(map(com, R))):
                for q in look.get(im, []):
                    if q not in orbit: bad += 1
    crossbad = crosses = 0
    if n <= 6:
        for r, (l, up, B) in Z.items():
            low = {l[i] for i in range(n) if (i % 2 == 0) == up}
            k = len(low)
            for s in S:
                if {x for x in range(n) if s[x] < k} != low: continue
                if s not in B: crossbad += 1
                if k == n: continue
                m, z = s.index(k-1), s.index(k)
                if (m, z) not in r:
                    crosses += 1
                    u = list(s); u[m], u[z] = k, k-1
                    if tuple(u) not in B: crossbad += 1
    l2bad = 0
    if n >= 5:
        for r, (l, up, B) in Z.items():
            k = sum((i % 2 == 0) == up for i in range(n))
            t = k-1 if up else k     # 0-based value t
            D = [0]*n
            for s in B:
                pt = s.index(t)
                for c in range(n):
                    if c != t: D[c] |= 1 if s.index(c) < pt else 2
            if any(D[c] != 3 for c in range(n) if c != t): l2bad += 1
    print(f"n={n} posets={len(Z)} |B|={len(base[True])} injective={injective} inverse-is-zigzag={invhits} "
          f"counterexamples={bad} crossings={crosses} crossing-failures={crossbad} lemma2-failures={l2bad}", flush=True)
