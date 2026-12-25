# Independent check of the conjecture in the left regular representation of H_q(S_n), mod p.
# T_a e_w = e_{s_a w} if w^-1(a) < w^-1(a+1), else (q-1) e_w + q e_{s_a w}.
import itertools, numpy as np
P = 1000003
def run(n, q, seed=1):
    perms = list(itertools.permutations(range(n))); idx = {w: i for i, w in enumerate(perms)}
    N = len(perms); L = []
    for a in range(n-1):
        sw = np.zeros(N, dtype=np.int64); up = np.zeros(N, dtype=bool)
        for i, w in enumerate(perms):
            sw[i] = idx[tuple(a+1 if x == a else a if x == a+1 else x for x in w)]
            up[i] = w.index(a) < w.index(a+1)
        L.append((sw, up))
    def T(a, v):
        sw, up = L[a]          # coefficient of e_w in T_a v
        # e_w receives v[s w] (if s w is up) or q v[s w] (if s w is down), and (q-1)v[w] if w is down
        r = np.where(up[sw], v[sw], q*v[sw]) + np.where(up, 0, (q-1)*v)
        return r % P
    def t(l, v):               # t_l = 1 + T_l t_{l+1}
        r = v
        for a in range(n-2, l-1, -1): r = (v + T(a, r)) % P
        return r
    rng = np.random.default_rng(seed)
    for i in range(n):
        for j in range(n):
            m = 0; v = rng.integers(0, P, N)
            while v.any():
                v = (t(i, t(j, v)) - t(j, t(i, v))) % P; m += 1
                assert m < 50
            b2 = -(-(n-1-j)//2) + 1
            assert m <= b2 and (i > j or m <= j-i+1), (n, q, i, j, m)
            if i < j and q % P not in (0, 1): assert m == min(b2, j-i+1), ("not sharp", n, q, i, j, m)
for n in range(1, 8):
    for q in (0, 1, 2, P-1, 12345): run(n, q)
    print("n =", n, "ok", flush=True)
