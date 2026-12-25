import bisect, sys
import numpy as np
N=int(sys.argv[1])
phi=np.arange(N+1,dtype=np.int64)
sieve=np.ones(N+1,dtype=bool); sieve[:2]=False
for p in range(2,int(N**0.5)+1):
    if sieve[p]: sieve[p*p::p]=False
for p in np.nonzero(sieve)[0]:
    phi[p::p]-=phi[p::p]//p
phi=phi.tolist(); isp=sieve.tolist()
tails=[];pc=0;bad=0;first=None;maxdiff=0
for n in range(1,N+1):
    v=phi[n]
    i=bisect.bisect_left(tails,v)
    if i==len(tails): tails.append(v)
    else: tails[i]=v
    if isp[n]: pc+=1
    if n>=2 and len(tails)!=pc:
        bad+=1
        if first is None: first=(n,len(tails),pc)
print(N,bad,first,len(tails),pc)
