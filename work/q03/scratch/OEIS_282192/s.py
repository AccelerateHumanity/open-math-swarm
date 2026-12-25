import numpy as np
N=10**8
spf=np.zeros(N+1,dtype=np.int32)
is_p=np.ones(N+1,dtype=bool);is_p[:2]=False
for i in range(2,int(N**.5)+1):
    if is_p[i]: is_p[i*i::i]=False
primes=np.nonzero(is_p)[0]
# squarefree semiprimes: p*q, p<q
sq=np.zeros(N+1,dtype=bool)
for p in primes:
    if p*p>N: break
    qs=primes[(primes>p)&(primes<=N//p)]
    sq[p*qs]=True
cov=np.zeros(N+1,dtype=bool)
# for each n, small primes suffice typically; greedy: iterate over small primes
for p in primes[:3000]:
    cov[p:]|=sq[:N+1-p]
bad=np.nonzero(~cov[31:])[0]+31
print("uncovered by first 3000 primes:",len(bad),bad[:20])
ok=[]
for n in bad:
    found=False
    for p in primes:
        if p>n: break
        if sq[n-p]: found=True;break
    if not found: print("COUNTEREXAMPLE",n)
print("done")
