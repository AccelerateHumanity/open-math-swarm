import numpy as np, sympy as sp
from math import comb
# h*(Sylv_d^k) = (k+1)*A + B ; test real-rootedness for all K=k+1 via exact Sturm + sign on K grid
s=[2,3,7,43,1807,3263443]
def AB(d):
    h=np.zeros(1,dtype=np.int64); L=1
    for x in s[:d-1]: L*=x
    c=np.zeros(1,dtype=np.int64)
    for x in s[:d-1]: c=(c[:,None]+np.arange(x)*(L//x)).ravel()
    q=c//L; f=c%L; A=[0]*(d+3);B=[0]*(d+3)
    for v in range(d+1):
        m=(q==v)&(f>0); n=int(m.sum()); F=int(f[m].sum())
        A[v+1]+=n*L-F; B[v+1]+=n; A[v+2]+=F; B[v+2]-=n
        z=int(((q==v)&(f==0)).sum()); B[v]+=z; A[v+1]+=z*L; B[v+1]-=z
    return A,B
t=sp.symbols('t')
for d in range(2,7):
    A,B=AB(d); print(d,"A",A,"B",B)
    for K in list(range(1,60))+[10**3,10**6,10**12]:
        p=sp.Poly(sum((K*a+b)*t**i for i,(a,b) in enumerate(zip(A,B))),t)
        # count real roots with multiplicity
        n=sum(m*sp.Poly(g,t).count_roots() for g,m in p.factor_list()[1])
        if n!=p.degree(): print("NOT real rooted d",d,"k",K-1,n,p.degree())
