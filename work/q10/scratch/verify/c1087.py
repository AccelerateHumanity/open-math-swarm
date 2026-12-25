import random,itertools as I,math
from collections import Counter
from math import comb
random.seed(1)
D=lambda p,q:(p[0]-q[0])**2+(p[1]-q[1])**2
def ck(P):
    n=len(P)
    I3=mid=0
    for t in I.combinations(P,3):
        s=[D(a,b) for a,b in I.combinations(t,2)]
        if len(set(s))<3:
            I3+=1
            (a,b,c)=t
            if (b[0]-a[0])*(c[1]-a[1])==(b[1]-a[1])*(c[0]-a[0]): mid+=1
    m=Counter(D(a,b) for a,b in I.combinations(P,2))
    Q=sum(comb(v,2) for v in m.values())
    dg=sum(len({D(a,b) for a,b in I.combinations(s,2)})<6 for s in I.combinations(P,4))
    assert (n-3)*I3<=4*dg and dg<=(n-3)*I3+Q and mid<=comb(n,2),(P,)
    return n,I3,Q,dg
N=0
for _ in range(3000):
    g=random.choice([3,4,5,8,20,60]); n=random.randint(1,min(12,g*g))
    ck(random.sample([(x,y) for x in range(g) for y in range(g)],n)); N+=1
for k in range(2,6): print(ck([(x,y) for x in range(k) for y in range(k)]))
print(ck([(x,0) for x in range(20)]))
print(N,"ok",(11*math.e-3)/(5*math.e-1))
