from sympy import isprime, primerange
N=200000
P=[p for p in primerange(2,N) if p>=4 and isprime(3*p-10)]
bad=[]
for n in range(6,N):
    ok=False
    for p in P:
        if p>=n: break
        if isprime((p-1)*(n-p)-1): ok=True;break
    if not ok: bad.append(n)
print(bad[:20])
