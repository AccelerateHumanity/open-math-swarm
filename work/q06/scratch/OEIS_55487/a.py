import sys
from sympy import isprime, factorint, divisors
from math import factorial, isqrt
def mintot(N):
    divs=divisors(N); ds=set(divs)
    primes=[d+1 for d in divs if isprime(d+1)]
    best={1:1}
    for p in sorted(primes,reverse=True):
        new={}
        for d,m in best.items():
            pk=p; ph=p-1
            while N%(d*ph)==0:
                key=d*ph; val=m*pk
                if key not in best or val<best[key]:
                    if key not in new or val<new[key]: new[key]=val
                pk*=p; ph*=p
        for k,v in new.items():
            if k not in best or v<best[k]: best[k]=v
    return best.get(N)
def pq(n):
    N=factorial(n); s=isqrt(N)
    for d in sorted(divisors(N)):
        p=d+1
        if p> s and isprime(p) and isprime(N//d+1): return p,N//d+1
    return None
for n in range(int(sys.argv[2]) if len(sys.argv)>2 else 1,int(sys.argv[1])):
    N=factorial(n); a=mintot(N); r=pq(n)
    print(n,isprime(N+1),a,r, r and r[0]*r[1]==a, flush=True)
