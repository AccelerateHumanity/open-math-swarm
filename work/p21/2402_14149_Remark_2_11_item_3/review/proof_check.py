"""Independent recheck of the proof steps for E[T_MRCA(2,0)] = (1+K)^2.
(a) symbolic, two atoms: value, eq. (4) and int u = K + cA + K^2/2;
(b) the supersolution inequalities, exact rationals, random atomic measures;
(c) simulation as in the Lean definition (jump chain, Exp(1)/total rate) for non-atomic mu;
(d) exact comparison for random dominated pairs of equal mass, by solving the linear system."""
import random
from fractions import Fraction as F
import sympy as sp, numpy as np
def system(ls, ws):
    k=len(ls); c=sum(ws); A=sp.Symbol('A'); u=sp.symbols('u0:%d'%k)
    V=lambda i,j:(1+ls[i]*u[j]+ls[j]*u[i])/(ls[i]+ls[j])
    eq=[(2*c+1)*A-1-2*sum(w*x for w,x in zip(ws,u))]
    eq+=[(ls[i]+c)*u[i]-1-ls[i]*A-sum(ws[j]*V(i,j) for j in range(k)) for i in range(k)]
    s=sp.solve(eq,[A,*u],dict=True); assert len(s)==1
    return s[0][A],[s[0][x] for x in u]
l=sp.symbols('l1 l2',positive=True); w=sp.symbols('w1 w2',positive=True)
A,u=system(l,w); K=w[0]/l[0]+w[1]/l[1]; c=w[0]+w[1]
assert sp.simplify(A-(1+K)**2)==0
for i in range(2):
    h=sum(w[j]/(l[i]+l[j]) for j in range(2))
    assert sp.simplify(u[i]*(1+h)-1/l[i]-A-h/l[i]-sum(w[j]*u[j]/(l[i]+l[j]) for j in range(2)))==0
assert sp.simplify(w[0]*u[0]+w[1]*u[1]-K-c*A-K**2/2)==0
print("(a) two atoms, symbolic: value, equation (4), integral of u: ok")
random.seed(11); R=lambda:F(random.randint(1,40),random.randint(1,40)); n=0
for _ in range(400):
    at=[(R(),R()) for _ in range(random.randint(1,5))]; c=sum(q for _,q in at)
    d=F(1)
    while sum(q/x for x,q in at if x<d)>=F(1,2): d/=2
    b=2*(1+2*c); a=1+b*c/d**2; phi=lambda x:a+b/x
    B=2+2*c+2*sum(q*phi(x) for x,q in at)
    W=lambda x,y:1+1/(x+y)+B+(x*phi(y)+y*phi(x))/(x+y)
    assert (2*c+1)*B==1+(2*c+1)+2*sum(q*(B+phi(x)) for x,q in at)
    for x in [y for y,_ in at]+[R()/50 for _ in range(3)]+[R()*50 for _ in range(3)]:
        assert (x+c)*(B+phi(x))>=1+(x+c)+x*B+sum(q*W(x,m) for m,q in at)
        m=R(); assert (x+m)*W(x,m)==1+(x+m)+x*(B+phi(m))+m*(B+phi(x)); n+=1
print("(b) supersolution, exact, %d states: ok"%n)
rng=np.random.default_rng(3)
def sim(c,samp,N):
    a=np.zeros((N,2)); t=np.zeros(N); idx=np.arange(N)
    while len(idx):
        s=a[idx]; r=np.where(s==0,c,s); both=(s==0).all(1); tot=r.sum(1)+both
        t[idx]+=rng.exponential(size=len(idx))/tot
        x=rng.random(len(idx))*tot
        j=np.where(x<r[:,0],0,np.where(x<r[:,0]+r[:,1],1,2)); keep=j<2
        ii=idx[keep]; jj=j[keep]; act=a[ii,jj]==0
        a[ii,jj]=np.where(act,samp(len(ii)),0.); idx=ii
    return t.mean(),t.std()/N**.5
for name,c,samp,K in [("Gamma(4,1), c=1",1.,lambda n:rng.gamma(4,1,n),1/3),
  ("uniform(1/2,2), c=1.5",1.5,lambda n:rng.uniform(.5,2,n),float(sp.log(4))),
  ("density 5 l^4 on (0,1), c=.7",.7,lambda n:rng.random(n)**.2,.7*1.25)]:
    m,s=sim(c,samp,1000000); print("(c) %s: sim %.4f +- %.4f, formula %.4f"%(name,m,s,(1+K)**2)); assert abs(m-(1+K)**2)<4.5*s
for _ in range(25):
    k=random.randint(1,3); ws=[R() for _ in range(k)]; hi=random.sample(range(2,30),k); lo=[]
    for x in hi:
        while True:
            y=F(random.randint(1,4*x),4)
            if y not in lo: lo.append(y); break
    q=lambda z:[sp.Rational(F(v).numerator,F(v).denominator) for v in z]
    A1=system(q(hi),q(ws))[0]; A2=system(q(lo),q(ws))[0]
    assert A1<=A2 and A1==(1+sum(a/b for a,b in zip(q(ws),q(hi))))**2
print("(d) 25 dominated pairs: ok")
