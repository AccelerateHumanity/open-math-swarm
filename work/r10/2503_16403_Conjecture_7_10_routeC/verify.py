# checks c1 = int_0^1 x^(l1-1-m)(1-x)^m R(x) dx against exact chain counts
from sympy import symbols,Poly,Rational,expand,binomial
from fractions import Fraction as F
from c1 import lin,connected,stricts
x=symbols('x'); X=1-x
def e(n): return Poly(1,x) if n==0 else Poly((1-2*x)*X**(n-1),x)
def Et(lam,mu):
    m=len(mu); s=m+1; N=lam[0]+1
    g=[e(n) for n in range(N)]
    for _ in range(m): g=[g[0]]+[g[i]-g[i-1] for i in range(1,N)]
    for k in range(1,m+1):
        S=[];a=Poly(0,x)
        for q in g: a=a+q; S.append(a)
        L=lam[k] # lambda_{k+1}
        g=[S[n]-(S[L] if n>=mu[k-1] else 0) for n in range(L+1)]
    return g
def K(n,nu):
    if n==0: return 1
    if n>nu[0]: return 0
    def ch(c,i):
        if i==len(nu): return 1
        return 1+sum(ch(b,i+1) for b in range(1,min(c-1,nu[i])+1))
    return ch(n,1)
def formula(lam,mu):
    m=len(mu)
    if any(lam[i]<mu[i-1] for i in range(1,m+1)): return F(0)
    nu=lam[m+1:]; g=Et(lam,mu)
    R=sum((g[n]*K(n,nu) for n in range(nu[0]+1)),Poly(0,x))
    # positivity on a grid
    assert all(R.eval(Rational(i,40))>=0 for i in range(41)),(lam,mu)
    I=(R*Poly(x**(lam[0]-1-m)*X**m,x)).integrate(x)
    v=I.eval(1)-I.eval(0); return F(int(v.p),int(v.q))
cnt=0
for M,Lm in((6,5),(7,3)):
  for l in range(2,Lm+1):
    for lam in stricts(M,l):
        for m in range(0,l-1):
            for mu in stricts(M,m):
                if any(a>=b for a,b in zip(mu,lam)): continue
                f=formula(lam,mu); c=lin(lam,mu)
                assert f==c,(lam,mu,f,c); cnt+=1
print("all agree",cnt)
# Correia's Prop. (linear term) on the same shapes, W from his defining system
from math import comb, factorial as fa
def B(a,b): return F(fa(a-1)*fa(b-1),fa(a+b-1))
def correia(lam,mu):
    L=lam[0]; h=len(lam)-1; p=len(mu); u=[0]+list(mu)+[1]*(h-p)
    W=[0]*(h+2)
    for j in range(h,0,-1):
        W[j]=int(j>p)-sum((-1)**(i-j)*(comb(lam[i]-u[j]+i-j,i-j) if lam[i]>=u[j] else 0)*W[i] for i in range(j+1,h+1))
    return B(L-h,h+1)-sum(W[i]*F(lam[i]+2*i-L,lam[i]+L)*B(L-i,lam[i]+i) for i in range(1,h+1))
c2=0
for l in range(2,6):
  for lam in stricts(6,l):
    for m in range(0,l-1):
      for mu in stricts(6,m):
        if any(a>=b for a,b in zip(mu,lam)) or any(lam[i]<mu[i-1] for i in range(1,m+1)): continue
        v=correia(lam,mu); assert v==lin(lam,mu)>=2**(lam[0]-1)*B(lam[0],lam[0]); c2+=1
print("Correia formula and bound agree",c2)
