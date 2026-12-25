# Independent recheck of the PROOF (own code, not derived from finite.py / check_analytic.py).
#  A. exact rationals: coefficients of (x/log(1+x))^l equal E[binom(S,n)] computed from moments of S
#  B. exact/ball test of the Bernoulli-type pointwise bounds, and of A0,A1,A2 / e0,e1,e2 inequalities
#  C. the l >= 28 constants in exact integers / balls
#  D. closed condition (3) for l = 18..27 in ball arithmetic (rigorous)
#  E. l = 11..17: D(n) > 0 at n = floor(0.47*3^l) in ball arithmetic
#  F. l = 5..10: Gr(l) from signed integrals only (no power series)
import random, sys
from fractions import Fraction as Q
from math import comb, factorial
from flint import arb, acb, ctx, fmpq
ctx.prec=160
def out(*a): print(*a,flush=True)
# A
N=16
lg=[Q((-1)**n,n+1) for n in range(N)]
mul=lambda a,b:[sum(a[i]*b[n-i] for i in range(n+1)) for n in range(N)]
inv=[Q(1)]
for n in range(1,N): inv.append(-sum(lg[k]*inv[n-k] for k in range(1,n+1)))
u=[Q(1,factorial(n+1)) for n in range(N)]   # E e^{tX} for X uniform on [0,1]
p=[Q(1)]+[Q(0)]*(N-1); m=p[:]; ok=True
for l in range(1,9):
    p=mul(p,inv); m=mul(m,u); mom=[m[k]*factorial(k) for k in range(N)]
    poly=[Q(1)]
    for n in range(N):
        ok&= sum(c*mom[i] for i,c in enumerate(poly))==p[n]
        new=[Q(0)]*(len(poly)+1)            # multiply by (s-n)/(n+1)
        for i,c in enumerate(poly): new[i+1]+=c/(n+1); new[i]-=c*n/(n+1)
        poly=new
out("A: G_n^(l)=E binom(S,n), l<=8, n<16, exact:",ok)
# B
random.seed(7); viol=und=0; mins=None
for _ in range(20000):
    l=random.randint(3,30); M=random.randint(l,250) if random.random()<.8 else l
    s=Q(random.randint(0,l*1000),1000)
    R=Q(1)
    for i in range(1,M+1): R*=1-s/i
    S=arb(fmpq(s.numerator,s.denominator)); a=arb(M).log(); la=arb(l).log()
    nu=(a-la)*arb(random.random())
    K=(-3*(a-la-nu)).exp()
    d=S*arb(fmpq(R.numerator,R.denominator))-(S*(1-S)*(-a*S).exp()-K*S*(-nu*S).exp())
    if d<0: viol+=1
    elif not d>=0: und+=1
out("B: pointwise bound violations",viol,"undecided (equality cases)",und)
bad=0
for _ in range(400):
    a=arb(random.uniform(.05,60)); x=(-a).exp()
    A0=(1-x)/a;A1=(1-(1+a)*x)/a**2;A2=(2-(2+2*a+a*a)*x)/a**3
    v=1-(1+a)*x; e0,e1,e2=arb(1),arb(0),arb(0)
    for l in range(1,41):
        e0,e1,e2=A0*e0,A0*e1+A1*e0,A0*e2+2*A1*e1+A2*e0
        for lo,hi in ((e0,a**-l),(e1,l/a*e0),(e2,(l+1)/a*e1),((v/a)**l*l/a,e1)):
            if lo>hi: bad+=1
out("B: averages violations",bad)
# C
out("C: 2(l+2)l^3 3^(l+1)<7^(l+2) for 28<=l<400:",all(2*(l+2)*l**3*3**(l+1)<7**(l+2) for l in range(28,400)),
    " e^30+1 <= M(28):",arb(30).exp()+1<=(47*3**28-1)//100, " e^29+1<=M(27)?",arb(29).exp()+1<=(47*3**27-1)//100)
# D
def cond(l,a):
    a=arb(a); v=1-(1+a)*(-a).exp()
    return v**l*(1-(l+1)/a), arb(l)**3*(l+1-3*a).exp()*(3*a/(l+1))**(l+1)
for l in range(17,30):
    n=47*3**l//100; a=arb(n-1).log(); L,Rr=cond(l,a)
    out("D",l,"(3) holds:",L>Rr,"a>l+1:",a>l+1,"nu ok:",a-arb(l).log()>=arb(l+1)/3,L.str(5),Rr.str(5))
# E,F: signed piece J_k(n)=int_k^{k+1} B_l(s) (-1)^(n-1) binom(s,n) ds, (-1)^n binom(s,n)=Gamma(n-s)/(Gamma(-s) n!)
def J(l,n,k):
    nf=acb(n+1).lgamma()
    def f(s,_):
        t=l-s; B=acb(0)                     # density from the right end: B_l(s)=B_l(l-s)
        if 2*k<l:
            for j in range(k+1): B+=(-1)**j*comb(l,j)*(s-j)**(l-1)
        else:
            for j in range(l-k): B+=(-1)**j*comb(l,j)*(t-j)**(l-1)
        return -B/factorial(l-1)*((acb(n)-s).lgamma()-nf).exp()*(-s).rgamma()
    return acb.integral(f,acb(k),acb(k+1),rel_tol=arb(2)**-50,abs_tol=arb(2)**-150).real
def D(l,n): return J(l,n,0)+sum((J(l,n,k) for k in range(1,l,2)),arb(0))
def G(l,n): return sum((J(l,n,k) for k in range(l)),arb(0))
for l in range(8,18):
    n=(47*3**l-1)//100; d=D(l,n); out("E",l,"n =",n,"D(n)>0:",d>0,"D/J0 =",(d/J(l,n,0)).str(6))
for l,g,h in ((5,113,126),(6,346,378),(7,1030,1099),(8,2995,3138),(9,8580,8862),(10,24303,24854)):
    good=D(l,h)>0; mid=all(G(l,n)>0 for n in range(g,h)); w=G(l,g-1)<0
    out("F",l,"D(%d)>0"%h,good,"signs right on [%d,%d)"%(g,h),mid,"sign wrong at",g-1,w,"=> Gr =",g if good and mid and w else None,
        "0.47:",100*g>47*3**l,"0.477:",1000*g<477*3**l)
