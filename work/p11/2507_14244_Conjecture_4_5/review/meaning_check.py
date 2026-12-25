"""Exact integer check of f_alpha(n) (paper (1.2)) for irrational alpha=(a+s*sqrt d)/b in (0,1):
f(0)=f(1)=0, all values computed up to the first 1 lie in {0,1}, and Remark 4.1's criterion with
x=1/alpha (exists k: floor(x*ceil(x*k)) >= ceil(x^2*k)) is met."""
from math import isqrt
def fl(p,q,d,r):
    """floor((p+q*sqrt d)/r), r>0, d not a square, exact"""
    t=isqrt(q*q*d)
    if q<0: t=-t-1
    return (p+t)//r
def ce(p,q,d,r): return -fl(-p,-q,d,r)
cnt=big=none=0
for d in (2,3,5,6,7,10,11,13):
  for b in range(1,8):
    for a in range(-15,16):
      for s in (1,-1):
        if fl(a,s,d,b)!=0: continue
        def f(n):
            m=fl(a*n,s*n,d,b)
            return fl((a*a+d)*n,2*a*s*n,d,b*b)-fl(a*m,s*m,d,b)
        assert f(0)==0==f(1)
        # x = b/(a+s sqrt d) = b(a-s sqrt d)/D
        D=a*a-d; g=1 if D>0 else -1
        X=(g*b*a,-g*b*s,g*D); X2=(X[0]**2+X[1]**2*d,2*X[0]*X[1],X[2]**2)
        n1=None
        for n in range(1,20000):
            v=f(n); assert v in (0,1)
            if v: n1=n; break
        k1=None
        for k in range(1,20000):
            c=ce(X[0]*k,X[1]*k,d,X[2])
            N=ce(X2[0]*k,X2[1]*k,d,X2[2])
            if fl(X[0]*c,X[1]*c,d,X[2])>=N:
                assert f(N)==1; k1=k; break
        cnt+=1; assert k1 is not None
        if n1 is None: none+=1
        else: assert n1==N; big=max(big,n1)
print("tested",cnt,"largest first n with f=1:",big,"; not reached below 20000:",none)
