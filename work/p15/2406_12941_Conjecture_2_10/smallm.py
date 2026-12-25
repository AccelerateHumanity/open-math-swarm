"""m<=7, all n. For n>=m-1 mpf_{m,n}(t) is a polynomial in n of degree m (writeup, Theorem D);
interpolate on n=m-1..2m-1, check at n=2m, compare t,t+1 (1<=t<=m-3) up to the threshold of Theorem B."""
from fractions import Fraction as F
from sweep_fn import seq
import sys
def ev(xs,ys,x):
    r=F(0)
    for i,xi in enumerate(xs):
        p=F(ys[i])
        for j,xj in enumerate(xs):
            if i!=j: p*=F(x-xj,xi-xj)
        r+=p
    return r
for m in range(4,int(sys.argv[1])+1):
    xs=list(range(m-1,2*m)); 
    Y={t:[seq(n,t,m)[m] for n in xs] for t in range(1,m-1)}
    for t in range(1,min(m-1,5)): assert ev(xs,Y[t],2*m)==seq(2*m,t,m)[m]
    for t in range(1,m-2):
        for n in range(1,m-1): assert seq(n,t+1,m)[m]<=seq(n,t,m)[m]
        top=2*(t+1)**2*(m-t-2)
        for n in range(m-1,top+1): assert ev(xs,Y[t+1],n)<=ev(xs,Y[t],n)
        print(f"m={m} t={t}->{t+1}: checked n<= {top}, larger n by Theorem B",flush=True)
