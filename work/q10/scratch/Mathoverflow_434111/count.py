import math, gmpy2
from sympy import sieve
N=3_000_000
ps=list(sieve.primerange(2, 60_000_000))[:N]
assert len(ps)==N
S=0; cnt=0; heur=0.0
checkpoints={10**4,10**5,10**6,2*10**6,3*10**6}
for k,p in enumerate(ps,1):
    S+=p
    if k%2==0 or k==1:
        if gmpy2.is_prime(S): cnt+=1
        if k%2==0: heur+=2/math.log(S)
    if k in checkpoints:
        print(k, cnt, round(k/(2*math.log(k))), round(heur), round(cnt/(k/(2*math.log(k))),4), round(cnt/heur,4), flush=True)
