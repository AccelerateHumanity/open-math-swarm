import sys
from sympy import isprime, factorint
f=sys.stdin
def conv(p,z,N,cache,s):
    if ':' not in s: return int(s)%p
    if s in cache: return cache[s]
    c,l=s.split(':'); c=int(c); w=pow(z,N//c,p); r=0
    for a in reversed(l.split(',')): r=(r*w+int(a))%p
    cache[s]=r; return r
for h in f:
    if not h.startswith('T '): continue
    _,nm,k,N,sz=h.split(); k=int(k);N=int(N);sz=int(sz)
    inv=f.readline().split(); rows=[f.readline().split() for _ in range(k)]
    if N<2**24:  # primes under 2^26 so the fast path is used
        p=N*(2**24//N)+1
    else: p=N*(2**50//N+1)+1
    while not isprime(p) or sz%p==0: p+=N
    assert p<2**62
    g=next(pow(a,(p-1)//N,p) for a in range(2,10**6) if all(pow(a,(p-1)//l,p)!=1 for l in factorint(N))) if N>1 else 1
    ch={}; X=[[conv(p,g,N,ch,s) for s in r] for r in rows]
    idc=0
    # row orthogonality on degrees: sum deg^2 = |G|
    assert sum(int(r[0])**2 for r in rows)==sz
    # column orthogonality sampled
    for e in range(k): assert (sum(X[i][1]*X[i][int(inv[e])] for i in range(k))%p!=0)==(e==1)
    print(nm,k,p);print(*inv)
    for r in X: print(*r)
    print(0)
