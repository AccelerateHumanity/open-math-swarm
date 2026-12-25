"""Independent recheck of Conjecture 15 (arXiv:2510.24280v2) and of every intermediate claim of the
proof. usage: proof_recheck.py BMAX BLOCKS. Direct recursion; heaps below 2*b*BLOCKS."""
import sys
B, N = int(sys.argv[1]), int(sys.argv[2])
npairs = nheaps = 0
for b in range(2, B + 1):
    for a in range(1, b):
        o, z = [], []
        for h in range(2 * b * N):
            opts = [(s + o[h - s][1], o[h - s][0]) for s in (a, b) if s <= h]
            # antagonistic mover: maximal own total, then least total of the opponent
            o.append(min(opts, key=lambda t: (-t[0], t[1])) if opts else (0, 0))
            z.append(max((s - z[h - s] for s in (a, b) if s <= h), default=0))
            assert z[h] == o[h][0] - o[h][1], ("conjecture", a, b, h)
        d = b - a
        for k in range(N):
            H, K = 2 * k * b, k * b
            for r in range(b):
                F, S = o[H + r], o[H + b + r]
                if b < 2 * a:
                    e = F[0] - K
                    assert F[1] == K and 0 <= e <= r and (r < a or e == a)
                    assert r >= a or e <= o[H + r + d][0] - K + d
                    assert S == (K + b, K + e)
                    if k:
                        E = lambda t: o[H - 2 * b + t][0] - (K - b)
                        assert e == (max(E(r), E(r + d) - d) if r < a else a)
                else:
                    p, q = o[r]
                    assert F == (K + p, K + q) and S == (K + b + q, K + p)
                    assert q <= p <= d and p <= q + a and p + q <= r and (p <= a or q >= a)
                    assert (p == q == 0) if r < a else p >= a
        npairs += 1; nheaps += len(o)
print("ok: pairs", npairs, "heaps", nheaps)
# the definition really distinguishes tie-breaking: three-move sets do have discrepancies
def disc(S, M):
    o, z = [], []
    for h in range(M):
        opts = [(s + o[h - s][1], o[h - s][0]) for s in S if s <= h]
        o.append(min(opts, key=lambda t: (-t[0], t[1])) if opts else (0, 0))
        z.append(max((s - z[h - s] for s in S if s <= h), default=0))
        if z[h] != o[h][0] - o[h][1]: return h
from itertools import combinations
print("first |S|=3 discrepancies:", [(S, disc(S, 300)) for S in combinations(range(1, 21), 3) if disc(S, 300) is not None][:5])
