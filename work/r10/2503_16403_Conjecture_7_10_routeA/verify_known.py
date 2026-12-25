# Independent check of Correia's Prop. (linear term), Lemma (W counts) and bound c1 >= 2^(L-1)B(L,L),
# against (a) log-zeta tables (c1.py), (b) the separately derived Pfaffian formula fast.c1 on large random shapes.
import sys, random
from itertools import combinations
from fractions import Fraction as F
from math import comb, factorial as f
exec(open('c1.py').read().split('if __name')[0])
import fast
B=lambda a,b:F(f(a-1)*f(b-1),f(a+b-1))
C=lambda L,i,x:F(x+2*i-L,x+L)*B(L-i,x+i)
def W(x,u,p):   # by the recursion defining W
    h=len(x)-1; w=[0]*(h+1)
    for j in range(h,0,-1):
        w[j]=(j>p)-sum((-1)**(i-j)*(comb(x[i]-u[j]+i-j,i-j) if x[i]>=u[j] else 0)*w[i] for i in range(j+1,h+1))
    return w
def Wcount(x,u,p): # by counting sequences z_i>...>z_{r-1}, u_j<=z_j<=x_{j+1}
    h=len(x)-1
    def g(i,top): # number of ways from index i, next z<top
        return (i>p)+(sum(g(i+1,z) for z in range(u[i],min(x[i+1],top-1)+1)) if i<h else 0)
    return [0]+[g(i,10**9) for i in range(1,h+1)]
def corr(x,mu,cnt=False):
    h=len(x)-1;p=len(mu);L=x[0]
    u=[0]+[mu[i-1] if i<=p else 1 for i in range(1,h+1)]
    w=W(x,u,p)
    if cnt: assert w==Wcount(x,u,p)
    return B(L-h,h+1)-sum(w[i]*C(L,i,x[i]) for i in range(1,h+1))
def conn(l,m):
    mm=m+(0,)*(len(l)-len(m))
    return all(a>b for a,b in zip(l,mm)) and all(mm[i]<=l[i+1] for i in range(len(l)-1))
k=0; eq=[]
for m in S:
    for l,x in c1from(m).items():
        if len(l)>len(m) and conn(l,m):
            assert corr(l,m,True)==x; bd=2**(l[0]-1)*B(l[0],l[0]); assert x>=bd
            if x==bd: eq.append((l,m))
            k+=1
print("exhaustive lam_1 <=",n,":",k,"shapes ok; equality at",eq)
random.seed(1); k=0; big=0
while k<int(sys.argv[2]):
    L=random.randint(9,28); r=random.randint(2,min(L,14))
    l=(L,)+tuple(sorted(random.sample(range(1,L),r-1),reverse=True))
    p=random.randint(0,r-1); m=[]
    for i in range(p):
        hi=min(l[i]-1,l[i+1],(m[-1]-1) if m else 99); lo=p-i
        if hi<lo: break
        m.append(random.randint(lo,hi))
    m=tuple(m)
    if len(m)!=p or not conn(l,m): continue
    v=corr(l,m); assert v==fast.c1(l,m) and v>=2**(L-1)*B(L,L)>0; k+=1; big=max(big,sum(l)-sum(m))
print("random:",k,"ok, up to",big,"cells")
