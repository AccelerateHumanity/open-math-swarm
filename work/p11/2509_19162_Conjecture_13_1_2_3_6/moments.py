"""Parts (4),(5),(7),(8): exact mode, mean, variance, skewness of a(n,k)=C(m,k)C(q,k)."""
from math import comb, sqrt
from fractions import Fraction as F
for n in range(2,401):
    m,q=n//2,n-n//2
    a=[comb(m,k)*comb(q,k) for k in range(m+1)]; N=sum(a); assert N==comb(n,m)
    assert a[(n+1)//4]==max(a)
    mu=F(sum(k*x for k,x in enumerate(a)),N); assert mu==F(m*q,n)
    c=[F(sum((k*n-m*q)**r*x for k,x in enumerate(a)),N*n**r) for r in range(5)]
    assert c[2]==F(m*m*q*q,n*n*(n-1))
    if n%2==0: assert c[3]==0
    else: assert abs(float(c[3])/float(c[2])**1.5+sqrt(n-1)/(m*q*(n-2)))<1e-12
    assert abs(c[4]/c[2]**2-3)<=1/c[2]
print("ok n<=400")
