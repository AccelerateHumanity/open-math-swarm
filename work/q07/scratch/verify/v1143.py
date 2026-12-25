import random, math
from sympy import primerange
pr=list(primerange(2,3000))
worst=1e9
for trial in range(3000):
    u=random.randint(1,60)
    P=random.sample(pr[:random.randint(u,len(pr))],u)
    M=max(P); al=random.choice([3,3.0001,3.5,4,math.pi])
    k=math.floor(al*M); assert k>=3*M
    a=random.randint(0,10**6)
    S=set(x for x in range(a+1,a+k+1) if any(x%p==0 for p in P))
    N=len(S)
    sums=set();diffs=set()
    for p in P:
        x=((a//p)+1)*p
        assert x in S and x+p in S and x+2*p in S
        sums.add(2*x+2*p); diffs.add(2*p)
        assert (x+p) in S
    assert len(diffs)==u and len(sums)<=N
    assert u<=N**(11/6)+1e-9
    worst=min(worst,N/u**(6/11))
print("ok worst ratio N/u^(6/11)",worst)
