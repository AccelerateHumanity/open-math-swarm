"""Independent exact check that the hypothesis of Conjecture 1.5 is satisfiable and its conclusion holds.
F[c][M] = least cost of splitting {1..M} into c nonempty intervals (nondecreasing in M).
A partition whose last (infinite) cell starts at s costs at least F[n-1][s-1]; once F[n-1][M] > 2^(3-n)/3
no last cell starting beyond M can be optimal, so the finite search below is exhaustive."""
from fractions import Fraction as Q
from itertools import permutations
def run(perm, n, N):
    k = len(perm) + 1
    p = [Q(0)] + list(perm) + [Q(1, 2**j) for j in range(k, N + 1)]
    S0, S1, S2 = [Q(0)], [Q(0)], [Q(0)]
    for j in range(1, N + 1):
        S0.append(S0[-1] + p[j]); S1.append(S1[-1] + j*p[j]); S2.append(S2[-1] + j*j*p[j])
    er = lambda i, j: (S2[j]-S2[i-1]) - (S1[j]-S1[i-1])**2/(S0[j]-S0[i-1])
    # whole-line moments: tail after N has mass 2^-N, mean N+2, variance 2
    w = Q(1, 2**N); T0, T1, T2 = S0[N]+w, S1[N]+w*(N+2), S2[N]+w*(2+(N+2)**2)
    assert T0 == 1
    tail = lambda i: (T2-S2[i-1]) - (T1-S1[i-1])**2/(T0-S0[i-1])
    F = {0: (Q(0), [()])}                     # M -> (cost, all optimal lists of cell ends)
    for c in range(1, n):
        G = {}
        for M in range(c, N + 1):
            cand = [(F[m][0] + er(m+1, M), m) for m in F if m < M]
            v = min(x for x, _ in cand)
            G[M] = (v, [t + (M,) for x, m in cand if x == v for t in F[m][1]])
        F = G
    V = min(F[M][0] + tail(M+1) for M in F if M < N)
    opt = [t for M in F if M < N and F[M][0] + tail(M+1) == V for t in F[M][1]]
    assert F[N-1][0] > V, "search not exhaustive"
    assert V == Q(8, 3 * 2**n)
    for t in opt: assert t[:n-3] == tuple(range(1, n-2)), (perm, n, t)
    return len(opt)
c = 0; s = set()
for k in range(2, 7):
    for perm in permutations([Q(1, 2**j) for j in range(1, k)]):
        for n in range(k+2, k+5): s.add(run(perm, n, n+7)); c += 1
print(c, "cases; numbers of optimal partitions:", s)
