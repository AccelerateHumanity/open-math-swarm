import gmpy2, sys
from gmpy2 import mpz
# N_k = (4105*17^k - 9)/16
small=[p for p in range(3,100000) if gmpy2.is_prime(p) and p!=17]
cnt=0
P=mpz(17)
for k in range(0,3001):
    N=(4105*P**k-9)//16
    assert N==15*17**(k+1)+17**k+sum(9*17**i for i in range(k)) if k<30 else True
    f=None
    for p in [2]+small[:2000]:
        if N%p==0 and N!=p: f=p;break
    if f is None:
        cnt+=1
        if gmpy2.is_prime(N,25): print("PRP",k,flush=True); break
print("survivors",cnt)
