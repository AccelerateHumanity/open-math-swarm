# For odd x <= 400, find primes p (p = 1 mod 3) with 3^x+1 = p*w^2, by testing whether
# (3^x+1)/s is a square for s = squarefree-candidate obtained by trial division of small primes.
# Direct approach: for primes p < 10^6 with p = 1 mod 3, and x odd < 400, test.
from sympy import primerange
from math import isqrt
sols = {}
P = [p for p in primerange(5, 200000) if p % 3 == 1]
for x in range(0, 300):
    N = 3**x + 1
    for p in P:
        if N % p == 0:
            q = N // p
            r = isqrt(q)
            if r*r == q:
                sols.setdefault(p, []).append((x, r))
for p in sorted(sols):
    print(p, sols[p])
print("max count", max(len(v) for v in sols.values()))
# y=0 check
for p in P:
    for x in range(0, 60):
        z2 = p*3**x+1; r=isqrt(z2)
        if r*r==z2: print("y=0", p, x, r, p+2)
