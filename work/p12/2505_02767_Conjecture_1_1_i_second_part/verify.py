# Exact check: coefficients of P_{n-1}P_{n+1}-P_n^2 for P_n(q)=sum_{k<=n} C(n+k,k)^m q^k
from math import comb
def P(n,m): return [comb(n+k,k)**m for k in range(n+1)]
def mul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r
def D(n,m):
    a=mul(P(n-1,m),P(n+1,m)); b=mul(P(n,m),P(n,m))
    b+= [0]*(len(a)-len(b))
    return [x-y for x,y in zip(a,b)]
for m in range(2,13):
    N=60
    bad=[(n,[(i,c) for i,c in enumerate(D(n,m)) if c<0][:2]) for n in range(1,N+1)]
    bad=[b for b in bad if b[1]]
    print(m,"first failure:",bad[0] if bad else None,"| #failing n<=60:",len(bad))
print("m=4,n=22,23 low coefficients:",D(22,4)[:4],D(23,4)[:4])
print("m=4 P22,P23,P24 low:",P(22,4)[:3],P(23,4)[:3],P(24,4)[:3])
