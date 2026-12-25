# Hand-checkable version: f=e4*g in x1..x4, g=2*h2*H12*e2-H22*H11-H21*h1*e3; coefficient breakdown by explicit products.
import itertools
from math import comb
def deg(d): return [e for e in itertools.product(range(d+1),repeat=4) if sum(e)==d]
def hk(a,b): return {e:comb(sum(x>0 for x in e)-1,b) for e in deg(a+b+1) if sum(x>0 for x in e)>b}
def mul(p,q):
    o={}
    for a,c in p.items():
        for b,d in q.items():
            k=tuple(i+j for i,j in zip(a,b)); o[k]=o.get(k,0)+c*d
    return o
h1=hk(0,0)
h2={e:1 for e in deg(2)}
P1=mul(mul(h2,hk(1,2)),hk(0,1)); P2=mul(hk(2,2),hk(1,1)); P3=mul(mul(hk(2,1),h1),hk(0,2))
for i in range(4):
    for j in range(i,4):
        e=[3,2,1,0]; e[i]+=1; e[j]+=1; e=tuple(e)
        a,b,c=(P.get(e,0) for P in(P1,P2,P3)); print(i+1,j+1,e,a,b,c,2*a-b-c)
