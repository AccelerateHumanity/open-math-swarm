"""Independent check of the counterexample family, built from the paper's definitions
(K, L, M, A, B constructed geometrically), with 4000-digit arithmetic."""
from mpmath import mp, mpf, sqrt, log
mp.dps=4000
def dot(x,y): return x[0]*y[0]+x[1]*y[1]
def add(x,y,c=1): return (x[0]+c*y[0],x[1]+c*y[1])
def mul(c,x): return (c*x[0],c*x[1])
def d(x,y): return sqrt(dot(add(x,y,-1),add(x,y,-1)))
def foot(K,P,Q):
    w=add(Q,P,-1); return add(P,w,dot(add(K,P,-1),w)/dot(w,w))
def J(p,x,y): return x*y if p==0 else (x**p+y**p)**(1/p)
def meet(P,Q,R,S):   # point of ray P->Q on line RS, with ray parameter
    n=(-(S[1]-R[1]),S[0]-R[0]); w=add(Q,P,-1)
    t=dot(add(R,P,-1),n)/dot(w,n); return add(P,w,t),t
def test(p,t=mpf(10)**-30):
    p=mpf(p)
    if p<1:
        s=mpf(1); r=mpf(1)/2
        while 2*r**(1-p)+r>=1: r/=2
        psi=mpf(1)
    else:
        r=mpf(1); s=mpf(1)/2
        while s+s**(p-1)>1/(40*p): s/=2
        psi=(s**p+s**2)/4
    k=(s/r)**(p-1)-t*(s/r)**(p-1)
    C=(mpf(0),mpf(0)); D=(r,mpf(0)); E=(-s*k,s*sqrt(1-k*k))
    q=(d(D,C)/d(C,E))**p; K=mul(1/(1+q),add(D,E,q))
    L=foot(K,C,D); M=foot(K,C,E)
    A=add(add(C,D),L,-1); B=add(add(C,E),M,-1)
    a=A[0]/D[0]; b=B[1]/E[1]
    assert 0<a<1 and 0<b<1, (a,b)
    assert dot(add(C,D,-1),add(E,D,-1))>0 and dot(add(C,E,-1),add(D,E,-1))>0
    E1=add(E,add(D,E,-1),(1-b)*psi)
    C1=add(B,add(E1,B,-1),-t)
    D1,t1=meet(C1,A,D,E); E1b,t2=meet(C1,B,D,E)
    assert t1>1 and t2>1 and d(E1,E1b)<mpf(10)**-40
    old=J(p,d(C,D),d(C,E)); new=J(p,d(C1,D1),d(C1,E1))
    return r,s,(new-old)/old
# The family is a limit t -> 0+; t must be far below the gap, which is tiny for p near 1.
mp.dps=4000
for p in ['-20','-3','-1','-0.1','0','0.1','0.5','0.9','0.99','1.01','1.05','1.2','1.5','2','3','10']:
    r,s,g=test(p,mpf(10)**-3000)
    print('p =',p,' r =',mp.nstr(r,5),' s =',mp.nstr(s,5),' relative (new-old) =',mp.nstr(g,6))
    assert g<0
print('all checks passed')
