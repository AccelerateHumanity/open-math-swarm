# Numerical checks of every step used in writeup.md (evidence only; proofs are in the text).
import mpmath as mp, numpy as np, random
mp.mp.dps=60; random.seed(3)
def poly(a):
    c=[mp.mpf(1)]
    for r in a:
        c=[(c[k] if k<len(c) else 0)-(r*c[k-1] if k else 0) for k in range(len(c)+1)]
    return c
def conv(a,b):
    d=len(a)-1; F=mp.factorial
    return [sum(a[i]*b[k-i]*F(d-i)*F(d-k+i) for i in range(k+1))/(F(d)*F(d-k)) for k in range(d+1)]
def roots(c): return sorted(mp.re(r) for r in mp.polyroots(c,maxsteps=2000,extraprec=400))
def score(a): return [mp.fsum(1/(x-y) for y in a if y is not x) for x in a]
def nrm(v,p): return mp.fsum(abs(x)**p for x in v)**(1/mp.mpf(p))
def jac(a,b,c):  # d(gamma_i)/d(alpha_j)
    n=len(a); h=conv(poly(a),poly(b)); g=poly(b); dg=[g[k]*(n-k)/n for k in range(n)]; dh=[h[k]*(n-k) for k in range(n)]
    Q=[conv(poly(a[:j]+a[j+1:]),dg) for j in range(n)]
    return mp.matrix([[mp.polyval(Q[j],c[i])/mp.polyval(dh,c[i]) for j in range(n)] for i in range(n)])
# 1. symmetric output, g(x)=f(-x) type: every ingredient of Theorem 1
worst=10; w2=10
for t in range(60):
    n=random.choice([3,4,5,6,7,8]); p=mp.mpf(random.choice([1.05,1.2,1.5,1.8,1.95])); q=p/(p-1)
    a=[mp.mpf(0)]
    for i in range(n-1): a.append(a[-1]+mp.exp(random.gauss(0,1.3)))
    b=sorted(-x for x in a)
    if t%2: # two unrelated symmetric inputs
        a=sorted([x-y for x,y in zip(a,a[::-1])]); b=[mp.mpf(0)]
        for i in range(n-1): b.append(b[-1]+mp.exp(random.gauss(0,1.3)))
        b=sorted([x-y for x,y in zip(b,b[::-1])])
    c=roots(conv(poly(a),poly(b))); A=jac(a,b,c); B=jac(b,a,c)
    u,v,s=score(a),score(b),score(c)
    assert max(abs(s[i]+s[n-1-i]) for i in range(n))<1e-25
    assert min(min(A),min(B))>0
    for M,x in ((A,u),(B,v)):
        y=M*mp.matrix(x); assert max(abs(y[i]-s[i]) for i in range(n))<1e-20
        assert all(abs(sum(M[i,j] for j in range(n))-1)<1e-20 and abs(sum(M[j,i] for j in range(n))-1)<1e-20 for i in range(n))
    z=mp.matrix([abs(x)**(p-1)*mp.sign(x) if abs(x)>1e-25 else 0 for x in s]); X=list(A.T*z)+list(B.T*z)
    worst=min(worst,1-mp.fsum(abs(x)**q for x in X)/mp.fsum(abs(x)**q for x in z))
    w2=min(w2,(nrm(s,p)**-q)/(nrm(u,p)**-q+nrm(v,p)**-q)-1)
print("Thm 1: min(1-|J^T z|^q/|z|^q)=",mp.nstr(worst,5)," min relative deficit",mp.nstr(w2,5))
# 2. n=3: closed form of R, trig second derivative, normal angle, superadditivity
def R(x,p): return mp.sin(x)**2/nrm([mp.sin(2*x/3+4*mp.pi*i/3) for i in range(3)],p)**2
e1=e2=0; m=10; hi=-10
for t in range(400):
    p=mp.mpf(random.uniform(1.001,1.999)); q=p/(p-1); A=[];
    for _ in range(2):
        a=[mp.mpf(0)]
        for i in range(2): a.append(a[-1]+mp.exp(random.gauss(0,1.5)))
        mm=sum(a)/3; A.append([x-mm for x in a])
    f,g=A; c=roots(conv(poly(f),poly(g))); P=[nrm(score(x),p)**-2 for x in (f,g,c)]
    aa=-poly(f)[2]; bb=poly(f)[3]; tau=-bb/(2*(aa/3)**mp.mpf(1.5)); e1=max(e1,abs(P[0]-aa/3*R(mp.acos(tau),p))/P[0])
    m=min(m,P[2]/(P[0]+P[1])-1)
    x=mp.mpf(random.uniform(.01,1.5707)); beta=mp.mpf(random.uniform(0,1)); beta=beta*2*x/3+(1-beta)*mp.pi/6
    Q=lambda tt:(mp.sin(mp.acos(tt))/mp.cos(2*mp.acos(tt)/3-beta))**2
    T=mp.tan(2*x/3-beta); form=Q(mp.cos(x))/mp.sin(x)**2*(4*mp.cot(x)*T+mp.mpf(8)/3*T*T-mp.mpf(10)/9)
    e2=max(e2,abs(mp.diff(Q,mp.cos(x),2)-form)); hi=max(hi,18*mp.cot(x)*T+12*T*T-5)
print("n=3: formula errors",mp.nstr(e1,3),mp.nstr(e2,3),"max of 18cT+12T^2-5:",mp.nstr(hi,5)," min P(h)/(P(f)+P(g))-1:",mp.nstr(m,5))
# 3. abstract 25x25 counterexample
n,mp_,mm=25,20,5; kp,km=14,2; J=np.zeros((n,n)); C0=n-kp-km
J[:20,:14]=1/20; J[20:,14:16]=1/5; J[:20,16:]=(1-14/20)/C0; J[20:,16:]=(1-2/5)/C0
E=np.eye(n)-1/n; ev=np.linalg.eigvalsh(E@(2*J@J.T)@E)
u=np.r_[np.ones(14)/14,-np.ones(2)/2,np.zeros(9)]; s=J@u; p=1.2;q=6
N=lambda v:(abs(v)**p).sum()**(1/p)
print("25x25: sums",J.sum(0).min(),J.sum(0).max(),J.sum(1).min(),J.sum(1).max(),"max eig 2JJ^T on mean-zero",ev[-1],"2(|s|/|u|)^q=",2*(N(s)/N(u))**q, "s",s[0],s[-1])
