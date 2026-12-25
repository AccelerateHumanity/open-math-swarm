"""Evidence only: full enumeration by genus of the unipotent numerical monoids in P(3,N) and U(3,N),
checking d*r^d <= e*n.  Children of S are S minus one minimal generator g; the new minimal
generators lie in (A minus g) u {ga, ag, gag : a in A}."""
import sys,random
from itertools import product
U=sys.argv[1]=="U"; G=int(sys.argv[2]); d=3 if U else 2
if U:
    one=(0,0,0); mul=lambda s,t:(s[0]+t[0],s[1]+t[1],s[2]+t[2]+s[0]*t[1]); A0=[(1,0,0),(0,1,0),(0,0,1)]
    def red(x,H):
        for u in product(*(range(i+1) for i in x)):
            c=x[2]-u[2]-u[0]*(x[1]-u[1])
            if c<0 or u==one or u==x or u in H: continue
            if (x[0]-u[0],x[1]-u[1],c) not in H: return True
        return False
else:
    one=(0,0); mul=lambda s,t:(s[0]+t[0],s[1]+t[1]); A0=[(1,0),(0,1)]
    def red(x,H):
        for u in product(*(range(i+1) for i in x)):
            if u==one or u==x or u in H: continue
            if (x[0]-u[0],x[1]-u[1]) not in H: return True
        return False
def child(H,A,g):
    H2=H|{g}; C=set()
    for a in A: ga=mul(g,a); C|={ga,mul(a,g),mul(ga,g)}
    return H2,frozenset((A-{g})|{x for x in C if x not in A and not red(x,H2)})
def ratio(H,A):
    k=1+max([max(h) for h in H],default=0)
    k=max(k,1); n=k**d-len(H)
    return len(A)*n/(d*k**d) if H else len(A)/d
lev={frozenset():frozenset(A0)}
for g in range(1,G+1):
    new={}
    for H,A in lev.items():
        for a in A:
            H2=H|{a}
            if H2 not in new: new[H2]=child(H,A,a)[1]
    lev=new; m=min((ratio(H,A),sorted(H)) for H,A in lev.items())
    print(sys.argv[1],"genus",g,"count",len(lev),"min e*n/(d*c) =",m,flush=True)
random.seed(1); best=(9,)
for _ in range(300):
    H,A=frozenset(),frozenset(A0)
    mode=random.random()
    for _ in range(25 if U else 60):
        L=sorted(A,key=lambda x:(max(x),x)); a=L[min(len(L)-1,int(random.expovariate(3*mode+.05)))]
        H,A=child(H,A,a); r=ratio(H,A)
        if r<best[0]: best=(r,len(H),sorted(H))
print("random walks: min ratio",best)
