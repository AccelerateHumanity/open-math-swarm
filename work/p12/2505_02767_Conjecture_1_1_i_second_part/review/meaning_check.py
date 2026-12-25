# independent check: full products, for the reading C(n+k,k)^m q^k
from math import comb
def P(m,n): return [comb(n+k,k)**m for k in range(n+1)]
def mul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r
def D(m,n):
    a,b=mul(P(m,n-1),P(m,n+1)),mul(P(m,n),P(m,n))
    assert len(a)==len(b)==2*n+1
    return [x-y for x,y in zip(a,b)]
print("m=4,n=23 negative coefficients:",[(j,c) for j,c in enumerate(D(4,23)) if c<0])
print("m=4 failing n<=40:",[n for n in range(1,41) if min(D(4,n))<0])
for m in range(2,13):
    print(m,"first failing n<=60:",next(((n,[j for j,c in enumerate(D(m,n)) if c<0]) for n in range(1,61) if min(D(m,n))<0),None))
for m in range(4,300):
    c=276**m+325**m-2*300**m+575**m-576**m
    assert c<0 and D(m,23)[2]==c
print("q^2 coefficient at n=23 negative and equal to formula, 4<=m<300")
