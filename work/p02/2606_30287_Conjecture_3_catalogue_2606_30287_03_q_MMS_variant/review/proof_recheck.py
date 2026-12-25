"""Independent recheck of the key facts of the proof (PROOF review).
1 symbolic: one-variable quadratic bounds, on 2<=r<=3, p=1/(1+r)
2 random real tests of the two pointwise bounds of the comparable case
3 exact rational tests of Theorem A, incl. p equal to subset sums
4 exact counts for Conjecture 3 via the trace on the special elements"""
import random, itertools, sys
from fractions import Fraction as F
from math import comb
import sympy as sp
random.seed(7)
y,r=sp.symbols('y r',real=True); p=1/(1+r); q=1-p; K=(17*r-20)/9
R=sp.Rational
Q={
'y>1':((10*q-R(16,3))*y**2-(10*r/3+R(1,12))*y+R(35,2)*q-R(13,3)+K,1,None),
'0<y<=1,(i)':(10*y*(q*y-r/3+q**3*(1-y+r/3))+R(35,2)*(q-q**3)-R(35,4)*y-y**2+K,0,1),
'0<y<=1,(ii)':(10*q*y*(2*y-1)+R(35,2)*p*q-R(35,4)*y-y**2+K,0,1),
'0<y<=2/5,(iii)':((30*p*q-1)*y**2+R(35,2)*p**2*q-R(35,4)*y+K,0,R(2,5)),
'z in[0,1/2]':(K-R(35,2)*p*q*(1-2*p)+(R(35,4)-10*q)*y-y**2,0,R(1,2)),
'z in[1/2,1]':(K-R(35,2)*p+R(35,4)*y-(10*p+1)*y**2+p**2*(R(35,2)-10*y*(8*r/9-y)),R(1,2),1),
'z>=1':((R(10,3)-10*p)*y**2+y/12+R(13,3)-R(35,2)*p+K,1,None)}
def pos_on(e,strict_at_2=False):
    """exact: e(r)>=0 on [2,3]; Sturm root count on the open interval"""
    n,d=sp.fraction(sp.together(e)); P=sp.Poly(n,r); 
    assert d.subs(r,R(5,2))>0
    s=P.count_roots(2,3) if P.degree()>0 else 0
    ends=[e.subs(r,2),e.subs(r,3)]
    return s,ends,e.subs(r,R(5,2))
for name,(e,lo,hi) in Q.items():
    P=sp.Poly(sp.expand(e),y); a,b,c=[sp.together(P.coeff_monomial(y**i)) for i in(2,1,0)]
    # exact interval check: minimise over y in [lo,hi] through discriminant or endpoints
    f=sp.lambdify((y,r),e,'math'); H=8.0 if hi is None else float(hi)
    m=min((f(float(lo)+(H-float(lo))*i/400,2+j/400),float(lo)+(H-float(lo))*i/400,2+j/400) for i in range(401) for j in range(401))
    print(name,'grid min',m)
    print('   lead coeff roots/ends',pos_on(a)[:2],' disc 4ac-b^2',[str(t) for t in pos_on(4*a*c-b*b)[:2]],
          ' at lo',[str(t) for t in pos_on(e.subs(y,lo))[:2]], '' if hi is None else (' at hi',[str(t) for t in pos_on(e.subs(y,hi))[:2]]))
for nm in('0<y<=1,(i)','0<y<=2/5,(iii)'):
    e,lo,hi=Q[nm]; print(nm,'d/dy at right end: roots in r, values at r=2,3:',pos_on(sp.diff(e,y).subs(y,hi))[:2])
T=1+q**2/p
print('K<=T(T-1-r/3):',sp.factor(sp.simplify(T*(T-1-r/3)-K)))
# 2
def mix(p,a,b,c,f):
    q=1-p
    return q**3*f(0)+p*q*q*(f(a)+f(b)+f(c))+p*p*q*(f(a+b)+f(a+c)+f(b+c))+p**3*f(a+b+c)
mh=ml=9; cnt=0
while cnt<60000:
    p=random.uniform(.25,1/3); q=1-p; rr=q/p
    if random.random()<.1: p=.25;q=.75;rr=3.
    if random.random()<.1: p=1/3-1e-7;q=1-p;rr=q/p
    a=1.; b=random.uniform(1-2*p,1); c=random.uniform(b/2,b)
    if random.random()<.2:b=1.
    if random.random()<.1:b=1-2*p
    if random.random()<.2:c=b/2
    if random.random()<.2:c=b
    c=min(max(c,b/2),b); assert b/2<=c<=b<=1 and b>=1-2*p-1e-15
    s=p*(a+b+c);a/=s;b/=s;c/=s;cnt+=1
    k=q*c;Kc=(17*rr-20)/9;TT=1+q*q/p
    lam=1 if b>=q else p/(1-b); rho=min(p,c/rr)
    cand=[random.uniform(-6,4),random.uniform(-1,1)]+[t+e for t in(1,1-b,1-c,0,1-a,1-a-b,1-a-c,1-b-c,-rr,(a-1)/rr) for e in(-1e-9,1e-9)]
    for Y in cand:
        l=mix(p,a,b,c,lambda x:1. if Y+x>1 else 0.)-p
        Phi=mix(p,a,b,c,lambda x:max(Y+x-1-k,0))-p*Y
        D=10*Y*Phi+17.5*l-13/3*(max(Y-1,0)**2-max(-Y-1,0)**2)-8.75*Y-Y*Y+Kc
        mh=min(mh,D)
        tau=TT if Y>1 else Y
        bal=rr*(Y>(a-1)/rr)-(Y<=-(a-1))
        ml=min(ml,l-p*q*(lam*tau+rho*bal))
print('comparable pointwise minima: high',mh,'low',ml,'heads',cnt)
# 3
def tail(w,p):
    q=1-p;t=F(0)
    for x in itertools.product((0,1),repeat=len(w)):
        if sum(a for a,b in zip(w,x) if b)>p:
            j=sum(x);t+=p**j*q**(len(w)-j)
    return t
n3=0;best=None
def one(w,p):
    global n3,best
    if max(w)>=1-p: assert tail(w,p)==p;return
    g=tail(w,p)/p;assert g>1,(w,p,g);n3+=1
    if best is None or g<best[0]:best=(g,w,p)
for m in range(2,7):
    for tup in itertools.combinations_with_replacement(range(1,7 if m<5 else 4),m):
        S=sum(tup);w=[F(t,S) for t in tup]
        ps={F(k,S) for k in range(1,S)}|{F(1,4),F(3,10),F(33,100),F(1,7),F(1,20)}
        for p in ps:
            if p<F(1,3): one(w,p)
for _ in range(1500):
    m=random.randint(3,8);tup=[random.randint(1,60) for _ in range(m)];S=sum(tup)
    one([F(t,S) for t in tup],F(random.randint(1,332),1000))
print('Theorem A strict in',n3,'cases; smallest ratio P/p',float(best[0]),best[1:])
# 4 
bad=0;n4=0;mr=9
for m in range(1,6):
  for tup in itertools.combinations_with_replacement(range(1,6),m):
    S=sum(tup)
    subs=[(sum(x),sum(a for a,b in zip(tup,x) if b)) for x in itertools.product((0,1),repeat=m)]
    for k in (20,60,200):
      for n in (3*k+max(1,k//10),3*k+k//4,3*k+k//2,4*k,6*k+1):
        N=sum(comb(n-m,k-j) for j,s in subs if s*n>=k*S);n4+=1
        rr=F(N,comb(n-1,k-1))
        if rr<1:bad+=1;print('below',tup,k,n,float(rr))
print('Conj 3 counts:',n4,'failures',bad)
# direct brute force that the trace formula counts k-sets correctly
for (n,k,tup) in((13,4,(3,2,2)),(14,4,(1,1,1,1)),(12,3,(5,1))):
    S=sum(tup);x=[F(n*t,S)-1 for t in tup]+[F(-1)]*(n-len(tup));assert sum(x)==0
    A=sum(1 for s in itertools.combinations(range(n),k) if sum(x[i] for i in s)>=0)
    m=len(tup);B=sum(comb(n-m,k-sum(z)) for z in itertools.product((0,1),repeat=m) if sum(a for a,b in zip(tup,z) if b)*n>=k*S)
    print('brute',n,k,tup,A,B,comb(n-1,k-1));assert A==B
