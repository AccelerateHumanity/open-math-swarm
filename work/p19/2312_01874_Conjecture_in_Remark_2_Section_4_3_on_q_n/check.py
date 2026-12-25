# Exact check of the inequality, of monotonicity in t, and of the identities used in the proof.
from fractions import Fraction as Q
from math import comb
def F(N,t,p): return sum(comb(N,k)*p**k*(1-p)**(N-k) for k in range(t))
eq=[]
for n in range(2,31):
    p=Q(1,n); a=[F(t*n-1,t,p) for t in range(1,31)]
    assert a[0]==(1-p)**(n-1)
    assert all(v==Q(1,2) for v in a) if n==2 else all(a[i]<a[i+1]<Q(1,2) for i in range(29)), n
print("a_t strictly increasing and < 1/2 for 3<=n<=30, t<=30; a_t = 1/2 for n=2 (exact)")
for m in range(1,8):
  for t in range(1,5):
    n=m+1; N=t*n-1; D=(N-t+1)*comb(N,t-1)
    for r in [Q(1,7),Q(1,2),Q(6,7)]:
      T=sum(r**i for i in range(m)); S=T+r**m
      dS=sum((j+1)*r**j for j in range(m)); V=sum((m-j)*r**j for j in range(m))
      x=r**m/S; y=1/S
      assert 1-x==T/S and 1-y==r*T/S and x*(1-x)**m==y*(1-y)**m
      assert dS+V==n*T and V==m*S-r*dS
      s=x*(1-x)**m
      dx=r**(m-1)*V/S**2; dy=-dS/S**2
      f=lambda z: D*z**(t-1)*(1-z)**(t*m-1)
      W=D*s**(t-1)*(r*T/S)**(m-1)/S**2
      assert f(x)*dx==W*V and -f(y)*dy==W*dS
      h=Q(1,10**6)  # numerical derivative of the tail
      assert abs((F(N,t,x+h)-F(N,t,x-h))/(2*h)+f(x))<Q(1,10**4)
print("identities of the proof hold")
