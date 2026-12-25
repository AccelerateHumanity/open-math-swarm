"""Exact test of identities (R) and (S) in the earlier proof (1337isnot1337/solved-conjectures, commit d676ae5)."""
import itertools,random
from fractions import Fraction as Fr
random.seed(3)
def B(x,k):
    r=Fr(1)
    for i in range(k): r=r*(x-i)/(i+1)
    return r
bad=0
for t in range(80):
    n=random.randint(1,5);q=random.random()*.5
    r=[[i==j or random.random()<q for j in range(n)] for i in range(n)]
    for k in range(n):
        for i in range(n):
            for j in range(n): r[i][j]=r[i][j] or (r[i][k] and r[k][j])
    Is=[I for I in range(1<<n) if all(I>>a&1 for b in range(n) if I>>b&1 for a in range(n) if r[a][b])]
    P=[a for a in itertools.product(range(n+1),repeat=n) if all(sum(a[e] for e in range(n) if I>>e&1)<=bin(I).count('1') for I in Is)]
    c=[random.randint(-3,6) for _ in range(n)];v=random.randint(-3,6)
    L=R=0
    for a in P:
        a0=n-sum(a);x=B(v-1,a0);y=B(v-1+a0,a0)
        for i in range(n): x*=B(c[i],a[i]);y*=B(c[i]+a[i]-2,a[i])
        L+=x;R+=y
    bad+=L!=R
    U,V=Fr(random.randint(-9,9),7),Fr(random.randint(-9,9),5)
    s=lambda a:sum(1 for z in a if z)
    bad+=sum(U**(sum(a)-s(a))*V**s(a) for a in P)!=sum(V**(sum(a)-s(a))*U**s(a)*(1-U+V)**(n-sum(a)) for a in P)
print('failures',bad)
