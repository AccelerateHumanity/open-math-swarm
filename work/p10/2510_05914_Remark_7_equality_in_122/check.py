"""Exact (rational) evolution of the full configuration law, no interval assumption,
compared with the claims of the write-up."""
from fractions import Fraction as F
from math import sqrt
def step(law,n,a,b):
    new={}
    for c,w in law.items():
        outs={0:w}
        for j in range(n+2):
            l=(c>>(j-1))&1 if j>0 else 0; r=(c>>j)&1
            p=[[F(0),b],[a,F(1)]][l][r]
            o2={}
            for x,v in outs.items():
                if p>0: o2[x|1<<j]=o2.get(x|1<<j,0)+v*p
                if p<1: o2[x]=o2.get(x,0)+v*(1-p)
            outs=o2
        for x,v in outs.items(): new[x]=new.get(x,0)+v
    return new
def interval(c):
    if c==0: return True
    while c%2==0: c//=2
    return c&(c+1)==0
for a,b in [(F(3,5),F(7,10)),(F(9,10),F(1,5)),(F(1,2),F(51,100)),(F(1),F(1,3)),(F(2,3),F(2,3))]:
    law={1:F(1)}; d=(1-a)*(1-b); u=a*b; s=1-d-u; r=d/u; rho=float(s)+2*sqrt(u*d)
    walk={1:F(1)}
    for n in range(0,25):
        p0=law.get(0,F(0))
        assert all(interval(c) for c in law) and sum(law.values())==1
        cnt={}
        for c,w in law.items(): k=bin(c).count('1'); cnt[k]=cnt.get(k,0)+w
        assert cnt=={k:v for k,v in walk.items() if v}
        assert sum(w*r**k for k,w in cnt.items())==r
        assert 0<=r-p0 and float(r-p0)<=sqrt(r)*rho**n+1e-12
        law=step(law,n,a,b)
        w2={}
        for k,v in walk.items():
            for kk,pp in ([(0,F(1))] if k==0 else [(k+1,u),(k,s),(k-1,d)]):
                w2[kk]=w2.get(kk,0)+v*pp
        walk=w2
    for m in range(25,1500):
        w2={}
        if m==25: walk={k:float(v) for k,v in walk.items()}; U,S,D=float(u),float(s),float(d)
        for k,v in walk.items():
            for kk,pp in ([(0,1.)] if k==0 else [(k+1,U),(k,S),(k-1,D)]): w2[kk]=w2.get(kk,0)+v*pp
        walk=w2
    print(a,b,"all exact checks n<=24 ok; P(Y_1500=0)=",walk[0]," claimed limit",float(r))
# Side remark: (134) of the paper fails at n = 2 (exact law, alpha = beta = 3/5).
a=b=F(3,5); law={1:F(1)}
for n in range(6):
    EY=sum(w*bin(c).count('1') for c,w in law.items())
    print("n",n,"E[Y_n] =",EY,"  bound (134) =",1+(a+b-1)*n,"  holds:",EY>=1+(a+b-1)*n)
    law=step(law,n,a,b)
