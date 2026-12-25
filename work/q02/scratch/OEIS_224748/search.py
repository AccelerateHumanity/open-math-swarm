import numpy as np
N=2*10**8
s=np.ones(2*N+1,dtype=np.bool_); s[:2]=False
for i in range(2,int((2*N)**0.5)+1):
    if s[i]: s[i*i::i]=False
primes=np.nonzero(s[:N+1])[0]
small=primes[:2000]
rem=primes[2:]  # p>=5
worst=0
for q in small:
    if len(rem)==0: break
    ok=s[rem+q-1] & (q<rem)
    rem=rem[~ok]
    worst=q
print("unresolved",len(rem),rem[:10],"max q needed",worst,"N",N)
