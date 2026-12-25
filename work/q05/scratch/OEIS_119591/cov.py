import sys
from sympy import primerange, n_order
M=int(sys.argv[2]); N=int(sys.argv[1])
ps=[p for p in primerange(3,100000) if (M%n_order(2,p)==0 or True)]
# primes p with p-1 | ... we need ord_p(n) | M; restrict to p with gcd(p-1,M) large: keep p where some divisor structure; simply p with (p-1) dividing M*?; use p where p-1 | M
ps=[p for p in primerange(3,10**6) if M%(p-1)==0 or (p-1)//__import__('math').gcd(p-1,M)<=1]
print(ps,flush=True)
# precompute for each p and residue r: bitmask of k in [0,M) with 2 r^k = 1 mod p, if ord_p(r)|M
full=(1<<M)-1
tab={}
for p in ps:
    t=[0]*p
    for r in range(1,p):
        m=0;x=1
        o=n_order(r,p)
        if M%o: continue
        for k in range(M):
            if (2*x)%p==1: m|=1<<k
            x=x*r%p
        t[r]=m
    tab[p]=t
res=[]
for n in range(2,N):
    m=0
    for p in ps:
        m|=tab[p][n%p]
        if m==full: break
    if m==full: res.append(n); print(n,flush=True)
print("done",len(res))
