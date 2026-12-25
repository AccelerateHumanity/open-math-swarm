# Exact check of P[Bin(tn-1,1/n) < t] against (1-1/n)^(n-1), attained at t=1.
from fractions import Fraction as F
from math import comb
bad=[]; ties=[]
for n in range(2,21):
    v=F(n-1,n)**(n-1)
    for t in range(1,31):
        N=t*n-1
        a=F(sum(comb(N,k)*(n-1)**(N-k) for k in range(t)), n**N)
        if t==1: assert a==v
        elif a==v: ties.append((n,t))
        if a<v: bad.append((n,t))
print("violations",bad,"; n with ties at t>1:",sorted({n for n,_ in ties}))
