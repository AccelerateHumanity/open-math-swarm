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
for M,Lm in((7,4),(6,6),(8,3)):
  for l in range(2,Lm+1):
    for lam in stricts(M,l):
        if M==7 and l==4 and lam[0]==7 and lam[1]==6 and lam[2]==5: continue
        for m in range(0,l-1):
            for mu in stricts(M,m):
                if any(a>=b for a,b in zip(mu,lam)): continue
                f=formula(lam,mu); c=lin(lam,mu)
                assert f==c,(lam,mu,f,c); cnt+=1
print("all agree",cnt)
