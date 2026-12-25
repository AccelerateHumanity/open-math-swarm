# Real finite free pairs, 50 digits: (1) p-Stam log ratio, (2) margin of the Hoelder-dual bound (D) with the true Jacobians
# J_f[i,k]=d gamma_i/d alpha_k computed from the convolution polynomial
import sys, random
import numpy as np
from hp import *
mp.mp.dps=50
def jac(a,b,h):
    # derivative of h wrt alpha_k is -( f/(x-alpha_k) boxplus g ) (degree n-1 term), gamma_i' = -dh/h'
    n=len(a);B=poly(b);J=mp.matrix(n,n)
    for k in range(n):
        q=[mp.mpf(0)]+[-c for c in poly(a[:k]+a[k+1:])]   # d/dalpha_k of coefficients
        D=[sum(mp.mpf(F(n-i)*F(n-t+i))/(F(n)*F(n-t))*q[i]*B[t-i] for i in range(t+1)) for t in range(n+1)]
        for i in range(n):
            J[i,k]=-mp.polyval(D,h[i])/mp.fprod(h[i]-h[j] for j in range(n) if j!=i)
    return J
def test(a,b,p):
    p=mp.mpf(p);q=p/(p-1);h=conv(a,b);n=len(a);s=V(h)
    mx=max(abs(v) for v in s);z=[mp.sign(v)*(abs(v)/mx)**(p-1) for v in s]
    Q=lambda v:sum(abs(t)**q for t in v)
    Y=[[sum(J[i,k]*z[i] for i in range(n)) for k in range(n)] for J in (jac(a,b,h),jac(b,a,h))]
    neg=min(min(jac(a,b,h)),min(jac(b,a,h)))
    return val(a,b,p),1-(Q(Y[0])+Q(Y[1]))/Q(z),neg
random.seed(5);R={}
for t in range(700):
    n=random.choice([3,3,4,5,6]);p=random.choice([1.05,1.2,1.5,1.8,1.95]);w=random.choice([.5,1.5,4])
    a=rts([random.gauss(0,w) for _ in range(n-1)]);sc=mp.exp(random.gauss(0,1.5));b=[sc*x for x in rts([random.gauss(0,w) for _ in range(n-1)])]
    try: x=test(a,b,p)
    except Exception as e: continue
    k=(n,p);o=R.get(k,(9,9,9,0));R[k]=(min(o[0],x[0]),min(o[1],x[1]),min(o[2],x[2]),o[3]+1)
for k in sorted(R): print(k,[mp.nstr(v,4) for v in R[k][:3]],R[k][3])
