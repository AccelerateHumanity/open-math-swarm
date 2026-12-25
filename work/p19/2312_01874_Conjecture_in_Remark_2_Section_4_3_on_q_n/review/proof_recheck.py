"""Independent recheck (reviewer PROOF). Exact arithmetic throughout."""
from fractions import Fraction as Q
from math import comb
import sympy as sp

# (1) a_t = P[Bin(tn-1,1/n)<t] as integers over n^(tn-1); compare consecutive t exactly
def num(n,t):
    N=t*n-1; return sum(comb(N,k)*(n-1)**(N-k) for k in range(t))
viol=[];eq=[]
for n in range(2,41):
    prev=None
    for t in range(1,41):
        c=num(n,t)
        if t==1: assert Q(c,n**(n-1))==(1-Q(1,n))**(n-1)
        else:
            l=prev*n**n
            if c<l: viol.append((n,t))
            if c==l: eq.append((n,t))
        prev=c
print("monotonicity n,t<=40: violations",viol,"; equalities only for n in",sorted({n for n,_ in eq}),len(eq))

# (2) symbolic identities: K_t' formula as rational functions of r with symbolic a
r,a,p=sp.symbols('r a p')
def F(N,t,z): return sum(sp.binomial(N,k)*z**k*(1-z)**(N-k) for k in range(t))
cnt=0
for n in range(2,6):
    m=n-1
    T=sum(r**i for i in range(m)); S=T+r**m; P=sp.diff(S,r)
    x=r**m/S; y=1/S
    s=r**m*T**m/S**(m+1)
    assert sp.cancel(x*(1-x)**m-s)==0 and sp.cancel(y*(1-y)**m-s)==0
    for t in range(1,5):
        N=t*n-1; D=(N-t+1)*sp.binomial(N,t-1)
        assert sp.expand(sp.diff(F(N,t,p),p)+D*p**(t-1)*(1-p)**(t*m-1))==0
        K=(1-a)*F(N,t,y)-a*(1-F(N,t,x))
        W=(r*T/S)**(m-1)/S**2
        assert sp.cancel(sp.together(sp.diff(K,r)-D*s**(t-1)*W*(P-a*n*T)))==0
        assert sp.simplify(K.subs(r,0))==0
        assert sp.expand(K.subs(r,1)-(F(N,t,sp.Rational(1,n))-a))==0
        cnt+=1
print("symbolic K' identity and endpoint values ok for",cnt,"pairs (n<=5,t<=4)")

# (3) P/T and s nondecreasing on [0,1]: grid, exact
for m in range(1,16):
    pr=None
    for j in range(0,41):
        u=Q(j,40);T=sum(u**i for i in range(m));S=T+u**m;P=sum((i+1)*u**i for i in range(m))
        cur=(P/T,u**m*T**m/S**(m+1))
        if pr: assert cur[0]>=pr[0] and cur[1]>=pr[1]
        pr=cur
print("P/T and s nondecreasing on grid, m<=15")
