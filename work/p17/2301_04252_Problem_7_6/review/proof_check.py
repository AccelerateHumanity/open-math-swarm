"""Independent finite check of Q = T u N (left zeros): brute force over conjugators in a finite box.
The undecidable set K is replaced by several small sets; the structure lemmas do not depend on K."""
from itertools import product
L = 4
ONE = ('1',)
def run(K):
    def act(u, n):
        for a in reversed(u):
            n = n + 1 if a == 't' else (0 if n in K else 1)
        return n
    def mul(p, q):
        if p == ONE: return q
        if q == ONE: return p
        if p[0] == 'p': return p
        return ('w', p[1] + q[1]) if q[0] == 'w' else ('p', act(p[1], q[1]))
    def val(w):
        r = ONE
        for a in w: r = mul(r, ('p', 0) if a == 'x' else ('w', a))
        return r
    words = [''.join(w) for l in range(1, L + 1) for w in product('tcx', repeat=l)]
    V = {w: val(w) for w in words}
    S = sorted(set(V.values()))
    small = [s for s in S if s[0] == 'p' or len(s[1]) <= 3]
    for a, b, c in product(small, repeat=3):
        assert mul(mul(a, b), c) == mul(a, mul(b, c))
    S1 = [ONE] + S
    # full definition, over g,h in the box S1. Exhaustive for word/word pairs (conjugators are factors);
    # for word/point pairs only a finite sample (the ideal argument excludes all g,h)
    def nc(a, b):
        G = [g for g in S1 if mul(a, g) == mul(g, b)]
        H = [h for h in S1 if mul(b, h) == mul(h, a)]
        return any(mul(mul(h, a), g) == b and mul(mul(g, b), h) == a for g in G for h in H)
    R = {(a, b): nc(a, b) for a in S for b in S}
    n = 0
    for p in words:
        for q in words:
            assert R[V[p], V[q]] == (p == q or ('x' in p and 'x' in q)); n += 1
    for m in range(50):
        assert (val('c' + 't' * m + 'x') == val('x')) == (m in K)
    return len(S), n
for K in [set(), {0}, {1, 3}, {0, 2, 4}, set(range(0, 50, 3)), set(range(50))]:
    print(sorted(K)[:5], run(K))
print('all assertions passed')
