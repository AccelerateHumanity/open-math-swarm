"""Independent check of the lower-bound formula, i = 1:
F_0([t_1,t_j]^r applied to the word v) = +-prod_{u=0}^{2r-1}(q-u), q = n-j+1, r = min(j-1, floor(q/2)),
v = 0^(j-1) (10)^r 0.. ; F_0(v) = product of letters r places above position j."""
from math import prod
def t(l, V, n):                       # right multiplication by t_l (l is 1-based)
    R = {}
    for w, c in V.items():
        for k in range(l-1, n):
            u = list(w); x = u.pop(l-1); u.insert(k, x); u = tuple(u)
            R[u] = R.get(u, 0) + c
    return R
def sub(A, B):
    R = dict(A)
    for w, c in B.items(): R[w] = R.get(w, 0) - c
    return {w: c for w, c in R.items() if c}
for n in range(2, 17):
    for j in range(2, n+1):
        q = n-j+1; r = min(j-1, q//2)
        v = (0,)*(j-1) + (1, 0)*r + (0,)*(q-2*r)
        V = {v: 1}
        for _ in range(r):
            V = sub(t(j, t(1, V, n), n), t(1, t(j, V, n), n))    # x -> x(t_1 t_j - t_j t_1)
        val = sum(c*prod(w[j-1-r:j-1]) for w, c in V.items())
        assert val == prod(q-u for u in range(2*r)), (n, j, val)
    print(n, "ok", flush=True)
