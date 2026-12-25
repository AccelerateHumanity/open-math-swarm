# Independent of the recurrence: E_n(1,x) from the explicit sum
#   E_n(1,x) = sum_{i<=n/2} C(n-i,i) (-x)^i   (integer binomials, then reduce mod p)
# compared with the recurrence, and the permutation indices over several periods.
from math import comb
for p, res in ((5, {2,3,15,94}), (7, {2,3,170})):
    M = p*(p*p-1); N = 3*M
    rec = {x: [1,1] for x in range(p)}
    for x in range(p):
        for n in range(2, N): rec[x].append((rec[x][-1]-x*rec[x][-2]) % p)
    perm = []
    for n in range(N):
        c = [comb(n-i,i) % p for i in range(n//2+1)]
        vals = [sum(ci*pow(-x,i,p) for i,ci in enumerate(c)) % p for x in range(p)]
        assert vals == [rec[x][n] for x in range(p)], (p,n)
        if len(set(vals)) == p: perm.append(n)
    assert perm == [n for n in range(N) if n % M in res]
    print(p, M, perm)
