"""Exact random test of the proof: sample symmetric B0 tensors, check conditions (3),(4) literally,
then check that K = min(t_p,t_q) and M-K behave as claimed, and that the unfolding is PSD (numpy)."""
import random
from fractions import Fraction as F
from itertools import product
import numpy as np
random.seed(1)
low = 0.0
for trial in range(600):
    m, n = random.choice([(1,2),(2,2),(2,3),(3,2),(3,3)])
    I = list(product(range(m), range(n)))
    a = {}
    for i,j in I:
        for k,l in I:
            if (i,j) != (k,l) and (i,j,k,l) not in a:
                v = F(random.choice([-3,-2,-1,0,0,1,2,3,5]))
                for idx in ((i,j,k,l),(k,j,i,l),(k,l,i,j),(i,l,k,j)): a[idx] = v
    N = m*n
    for i,j in I:   # smallest diagonal entry allowed by (3), (4)
        off = [a[i,j,k,l] for k,l in I if (k,l) != (i,j)]
        a[i,j,i,j] = N*max([F(0)]+off) - sum(off)
    bar = lambda i,j,k,l: F(0) if (i,j)==(k,l) else a[i,j,k,l]
    for i,j in I:
        S = sum(a[i,j,k,l]+a[i,l,k,j] for k in range(m) for l in range(n))
        assert S/2 >= 0
        for k in range(m):
            for j1 in range(n):
                for j2 in range(n):
                    assert S/(2*N) >= max(bar(i,j,k,j2), bar(i,j1,k,j))
    t = {p: sum(a[p+q] for q in I)/N for p in I}
    for p in I:
        assert t[p] >= 0 and sum(a[p+q]-min(t[p],t[q]) for q in I) >= 0
        for q in I:
            assert a[p+q] == a[q+p]
            assert p == q or a[p+q] <= min(t[p],t[q])
    ev = np.linalg.eigvalsh(np.array([[float(a[p+q]) for q in I] for p in I]))[0]
    low = min(low, ev)
print("ok; smallest eigenvalue seen (should be 0 up to rounding):", low)
