"""Independent numerical check of the proof in R^3: random generators -> edge decomposition -> volumes."""
import itertools, random
from fractions import Fraction as F
v=[(1,0,0),(0,1,0),(0,0,1),(1,-1,0),(1,0,-1),(0,1,-1)]
det=lambda a,b,c:a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def vol(G): return sum(abs(det(*t)) for t in itertools.combinations(G,3))
def split(g):
    y=[-sum(g)]+list(g); s=[F(0)]*6; idx={(0,1):0,(0,2):1,(0,3):2,(1,2):3,(1,3):4,(2,3):5}
    while any(y):
        i=next(k for k in range(4) if y[k]>0); j=next(k for k in range(4) if y[k]<0)
        d=min(y[i],-y[j]); y[i]-=d; y[j]+=d
        # d*(e_i-e_j); v_(0,m)=e_m-e_0, v_(a,b)=e_a-e_b for 1<=a<b
        if (min(i,j),max(i,j)) : 
            a,b=min(i,j),max(i,j); s[idx[a,b]]+= (d if i==b else -d) if a==0 else (d if i==a else -d)
    return s
best=0
for _ in range(20000):
    k=random.randint(3,8); G=[[F(random.randint(-9,9)) for _ in range(3)] for _ in range(k)]
    S=[split(g) for g in G]
    for g,s in zip(G,S):
        assert all(sum(s[e]*v[e][i] for e in range(6))==g[i] for i in range(3))
        assert 2*sum(map(abs,s))==sum(map(abs,g))+abs(sum(g))
    X=[sum(abs(s[e]) for s in S) for e in range(6)]
    a=vol(G); b=vol([[X[e]*c for c in v[e]] for e in range(6)]); t=sum(X)
    assert a<=b<=F(2,27)*t**3
    if t: best=max(best,a*6/t**3)
print("all inequalities hold; best ratio among random samples",float(best),"< 4/9")
