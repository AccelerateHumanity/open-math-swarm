"""Independent check of arXiv:2510.24280 Conjectures 11 and 12 and of the closed forms used in the
public proof (written from Definition 2 of the paper, not from the proof's code)."""
def outcomes(S, H):
    # o[(mover, other)][h], types 1 = friendly, 0 = antagonistic
    o = {(p, q): [] for p in (0, 1) for q in (0, 1)}
    for h in range(H + 1):
        new = {}
        for (p, q), _ in o.items():
            c = [(s + o[q, p][h - s][1], o[q, p][h - s][0]) for s in S if s <= h]
            if not c: new[p, q] = (0, 0); continue
            m = max(x for x, _ in c); t = [y for x, y in c if x == m]
            new[p, q] = (m, max(t) if p else min(t))
        for k in o: o[k].append(new[k])
    return o
N = 40; n11 = n12 = 0
for a in range(1, N + 1):
    for b in range(a + 1, 2 * a + 1):
        d = b - a; L = a + b; n = a // d
        if a % d == 0:                      # b/a = (k+1)/k with k = a/d
            o = outcomes((a, b), 6 * L + n * L)
            assert all(o[c] == o[1, 1] for c in o); n11 += 1; continue
        H = (n + 2) * a + n * b
        assert n * b < (n + 1) * a and (n + 2) * a < (n + 1) * b
        o = outcomes((a, b), H)
        for h in range(H):
            assert o[1, 1][h] == o[0, 0][h] == o[0, 1][h] == o[1, 0][h]
            t, r = divmod(h, L)             # closed form on its stated domain
            if t * d < a and (r < 2 * a or (t + 1) * d <= a):
                e = (t*b, t*a + d*min(t, r//d)) if r < a else ((t+1)*a + d*min(t+1, (r-a)//d), t*b)
                assert o[1, 1][h] == e, (a, b, h, e, o[1, 1][h])
        assert o[1, 1][H] == (a + n*b, (n+1)*a) and o[0, 0][H] == (a + n*b, n*b); n12 += 1
print("Conjecture 11 pairs:", n11, " Conjecture 12 pairs:", n12, " no exception")
