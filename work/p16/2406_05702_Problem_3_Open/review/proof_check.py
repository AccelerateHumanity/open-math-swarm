"""PROOF review, independent recomputation.
1 symbolic identities of the proof; 2 the family with DE on the x-axis, built from the definitions;
3 exact rational counterexamples for even p and p = 0; 4 the scalar bounds for p > 1."""
import random
from fractions import Fraction as F
import sympy as sp
from mpmath import mp, mpf, sqrt, nstr, exp

# 1 -------------------------------------------------------------- symbolic
r,s,k,m,t,psi,g,sg,be,S,a_,b_=sp.symbols('r s k m t psi g sigma beta S a b',positive=True)
ip=lambda P,Q: P[0]*Q[0]*r**2+P[1]*Q[1]*s**2-(P[0]*Q[1]+P[1]*Q[0])*r*s*k   # coordinates in basis u,v
l=1-m; a=l*(1+k*s/r); b=m*(1+k*r/s)
Z=lambda e: sp.simplify(sp.expand(e))==0
K=(m,l)
assert Z(ip((m-(1-a),l),(1,0))) and Z(ip((m,l-(1-b)),(0,1)))
rho=r/(k*s)                                     # kappa = k: rho*kappa*s = r
assert Z(a.subs(m,1/(1+rho))-1)
B0=k*(s+k*r)/(k*s+r)
assert Z(b.subs(m,1/(1+rho))-B0)
C1=(-t*(1-b_)*psi, b_-t*(1-b_)*(1-psi)); E1=((1-b_)*psi,1-(1-b_)*psi)
assert Z(sum(C1)-(b_-t*(1-b_))) and all(Z(C1[i]+(1+t)/t*((0,b_)[i]-C1[i])-E1[i]) for i in (0,1))
fC=sum(C1); tau=(1-fC)/(a_-fC); D1=[C1[i]+tau*((a_,0)[i]-C1[i]) for i in (0,1)]
assert Z(sum(D1)-1)
v=(E1[0]-C1[0],E1[1]-C1[1])
assert Z(ip(v,v)-((1+t)*(1-b_))**2*(psi**2*r**2+(1-psi)**2*s**2-2*psi*(1-psi)*r*s*k))
q=(s*(s+sg)/4); G=s+sg
assert Z(q**2+(1-q)**2*s**2-2*q*(1-q)*s*sg-(s**2*(1-G**2/2)+s**2*G**2/16*(1+s**2+2*s*sg)))
print('1 symbolic identities ok')

# 2 -------------------------------------------------------------- family from the definitions
def geo(C,D,E,ratio,C1):
    """ratio=|DK|/|KE|. Works in any exact or real field. Returns A,B,D1,E1 and ray parameters."""
    sub=lambda P,Q:(P[0]-Q[0],P[1]-Q[1]); dot=lambda P,Q:P[0]*Q[0]+P[1]*Q[1]
    K=tuple((D[i]+ratio*E[i])/(1+ratio) for i in (0,1))
    def foot(P,Q):
        w=sub(Q,P); c=dot(sub(K,P),w)/dot(w,w); return (P[0]+c*w[0],P[1]+c*w[1])
    L,M=foot(C,D),foot(C,E)
    A=(C[0]-L[0]+D[0],C[1]-L[1]+D[1]); B=(C[0]-M[0]+E[0],C[1]-M[1]+E[1])
    def hit(P):                                  # line DE is y=0
        c=C1[1]/(C1[1]-P[1]); return (C1[0]+c*(P[0]-C1[0]),C1[1]*0),c
    D1,c1=hit(A); E1,c2=hit(B)
    assert 0<A[1]<C[1] and 0<B[1]<C[1] and C1[1]>A[1] and C1[1]>B[1] and c1>1 and c2>1 and C1!=C
    assert D[0]<C[0]<E[0]                        # acute at D and E
    return A,B,D1,E1
def J(p,x,y): return x*y if p==0 else (x**p+y**p)**(1/p)
mp.dps=1500
rng=random.Random(7)
for p in ['-7.3','-2','-0.01','0','0.3','0.77','0.95','1.03','1.1','1.37','2','4.5','25']:
    p=mpf(p)
    if p<1:
        ss=mpf(1); rr=mpf(1)/3
        while 2*rr**(1-p)+rr>=1: rr/=3
        ps=mpf(1)
    else:
        rr=mpf(1); ss=mpf(1)/3
        while ss+ss**(p-1)>1/(40*p): ss/=3
        ps=ss*(ss+ss**(p-1))/4
    T=mpf(10)**-1000; kap=(ss/rr)**(p-1); kk=kap-T
    DE=sqrt(rr**2+ss**2+2*rr*ss*kk); h=rr*ss*sqrt(1-kk**2)/DE
    C=(mpf(0),h); D=(-sqrt(rr**2-h**2),mpf(0)); E=(sqrt(ss**2-h**2),mpf(0))
    if D[0]+DE-E[0]>mpf(10)**-1200: raise SystemExit('triangle')
    ro=(rr/ss)**p; mm=1/(1+ro); bb=mm*(1+kk*rr/ss)
    B=(bb*E[0],h+bb*(E[1]-h)); e1=E[0]+(1-bb)*ps*(D[0]-E[0])
    C1=(B[0]-T*(e1-B[0]),B[1]*(1+T))
    A,B2,D1,E1=geo(C,D,E,ro,C1)
    d=lambda P,Q: sqrt((P[0]-Q[0])**2+(P[1]-Q[1])**2)
    assert abs(E1[0]-e1)<mpf(10)**-400
    gap=(J(p,d(C1,D1),d(C1,E1))-J(p,rr,ss))/J(p,rr,ss)
    assert gap<0
    if p>1:                                      # 4 scalar bounds
        si=kap; gg=ss+si; bt=si*gg/(1+ss*si); SS=ss*si
        z=p*(bt*SS+bt**2*ss**2/2); y=p*(bt+gg**2/8)
        X=sqrt(1+2*bt*SS+bt**2*ss**2); Y=(1-bt)*sqrt(ps**2+(1-ps)**2*ss**2-2*ps*(1-ps)*SS)
        assert X**p<=1/(1-z) and Y**p<=SS/(1+y) and 1/(1-z)+SS/(1+y)<1+SS
    print('2 p=',nstr(p,5),' relative gap',nstr(gap,5))

# 3 -------------------------------------------------------------- exact examples
def n2(P,Q): return (P[0]-Q[0])**2+(P[1]-Q[1])**2
def lhs_less(p,x2,y2,X2,Y2):                      # J(new)<J(old), p even or 0, squares given
    if p==0: return X2*Y2<x2*y2
    q=p//2; new,old=X2**q+Y2**q, x2**q+y2**q
    return new<old if p>0 else new>old
def geoF(C,D,E,ratio,C1):
    try: return geo(C,D,E,ratio,C1)
    except (AssertionError,ZeroDivisionError): return None
for p in (2,4,0,-2,-4,1):
    best=None; rng=random.Random(p+100); N=0
    for _ in range(300000):
        C=(0.,1.); D=(-10**rng.uniform(-2,1),0.); E=(10**rng.uniform(-2,1),0.)
        x2,y2=n2(C,D),n2(C,E); C1=(rng.uniform(1.2*D[0],1.2*E[0]),10**rng.uniform(-1.5,.3))
        R=geoF(C,D,E,(x2/y2)**(p/2),C1)
        if not R: continue
        N+=1
        X,Y=n2(C1,R[2])**.5,n2(C1,R[3])**.5
        gp=J(p,X,Y)/J(p,x2**.5,y2**.5)-1
        if best is None or gp<best[0]: best=(gp,D[0],E[0],C1)
    print('3 p=',p,'admissible',N,'best float gap',best[0])
    if p==1: assert best[0]>-1e-12; continue
    f=lambda x:F(x).limit_denominator(200)
    C=(F(0),F(1)); D=(f(best[1]),F(0)); E=(f(best[2]),F(0)); C1=(f(best[3][0]),f(best[3][1]))
    x2,y2=n2(C,D),n2(C,E); R=geo(C,D,E,(x2/y2)**(p//2),C1)
    X2,Y2=n2(C1,R[2]),n2(C1,R[3])
    ok=lhs_less(p,x2,y2,X2,Y2)
    print('   exact: D=',D[0],' E=',E[0],' C1=',*C1,' violated exactly:',ok,
          float(J(p,float(X2)**.5,float(Y2)**.5)),float(J(p,float(x2)**.5,float(y2)**.5)))
    assert ok
print('all ok')
