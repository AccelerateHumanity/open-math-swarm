"""Independent recheck of the proof steps (reviewer's code).
1 exact: full first-step system vs. u=Phi(u); closed form for one atom; integral identity; explicit supersolution;
  strict decrease of u(l) at arbitrary l, also not in the support; Phi preserves decreasing v>=A
2 exact: the hypothesis v>=A in the averaging step cannot simply be dropped
3 simulation of the jump process itself (hitting time) against u
4 non-discrete mu (density on (0,1), K finite): iteration from A by quadrature, decreasing"""
import random, numpy as np
from fractions import Fraction as F
from sympy import Matrix, Rational as R
random.seed(11)
def full(ls,c):
    n=len(ls); st=[(i,j) for i in range(-1,n) for j in range(-1,n)]; ix={s:i for i,s in enumerate(st)}
    M=[[F(0)]*len(st) for _ in st]
    def mv(f): return [(i,c[i]) for i in range(n)] if f<0 else [(-1,ls[f])]
    for s in st:
        r=ix[s]
        for (t,q) in [((x,s[1]),q) for x,q in mv(s[0])]+[((s[0],x),q) for x,q in mv(s[1])]:
            M[r][r]+=q; M[r][ix[t]]-=q
        if s==(-1,-1): M[r][r]+=1
    X=Matrix(len(st),len(st),lambda i,j:R(M[i][j].numerator,M[i][j].denominator))
    from sympy.polys.matrices import DomainMatrix
    from sympy import QQ
    sol=DomainMatrix.from_Matrix(X).convert_to(QQ).lu_solve(DomainMatrix.ones((len(st),1),QQ)).to_Matrix()
    g=lambda a,b:F(int(sol[ix[(a,b)]].p),int(sol[ix[(a,b)]].q))
    return g(-1,-1),[g(i,-1) for i in range(n)],g
def Phi(ls,c,A,v,l):
    h=sum(ci/(l+m) for ci,m in zip(c,ls)); return 1/l+(A+sum(ci*vi/(l+m) for ci,vi,m in zip(c,v,ls)))/(1+h)
rf=lambda:F(random.randint(1,12),random.randint(1,12))*F(10)**random.randint(-2,2)
for _ in range(60):
    n=random.randint(1,4); ls=sorted({rf() for _ in range(n)}); n=len(ls); c=[rf() for _ in ls]; ct=sum(c)
    A,u,g=full(ls,c); K=sum(ci/l for ci,l in zip(c,ls))
    if n==1: assert u[0]-A==1/ls[0]+c[0]/(2*ls[0]**2)
    assert all(Phi(ls,c,A,u,l)==x for l,x in zip(ls,u))
    assert (2*ct+1)*A==1+2*sum(ci*x for ci,x in zip(c,u))
    assert sum(ci*x for ci,x in zip(c,u))==K+ct*A+sum(ci/l*sum(cj/(l+m) for cj,m in zip(c,ls)) for ci,l in zip(c,ls))
    G=sorted(set(ls+[rf() for _ in range(12)])); U=[Phi(ls,c,A,u,l) for l in G]
    assert all(x>y for x,y in zip(U,U[1:]))
    v=sorted((A+rf() for _ in ls),reverse=True); V=[Phi(ls,c,A,v,l)-1/l for l in G]
    assert all(x>=y for x,y in zip(V,V[1:]))
    d=ls[0]  # no mass strictly below d
    b=2*(1+2*ct); a=1+b*ct/d**2; ph=lambda x:a+b/x; B=2+2*ct+2*sum(ci*ph(l) for ci,l in zip(c,ls))
    W=lambda x,y: B if x==y==0 else B+ph(x+y) if x*y==0 else 1+1/(x+y)+B+(x*ph(y)+y*ph(x))/(x+y)
    for x in [F(0)]+G:
        for y in [F(0)]+G:
            q=(x or ct)+(y or ct)+(x==y==0); I=lambda x,H: sum(ci*H(m) for ci,m in zip(c,ls)) if x==0 else x*H(F(0))
            assert 1+q+I(x,lambda m:W(m,y))+I(y,lambda m:W(x,m))<=q*W(x,y)
    assert A<=B and all(x<=B+ph(l) for x,l in zip(u,ls))
print("1 ok")
avg=lambda l,A,v:(A+v/(l+1))/(1+1/(l+1))
print("2 one atom, v=0<A=1: average at l=1,5:",avg(F(1),F(1),F(0)),avg(F(5),F(1),F(0)),"(increasing)")
rng=np.random.default_rng(5); ls=np.array([.5,2.]); c=np.array([.4,.7]); ct=c.sum()
A,u,_=full([F(1,2),F(2)],[F(2,5),F(7,10)]); N=200000
for l0 in (.5,1.,2.):
    f=np.zeros((N,2)); f[:,0]=l0; T=np.zeros(N); al=np.arange(N)
    while len(al):
        x=f[al]; r=np.where(x==0,ct,x); both=(x==0).all(1); tot=r.sum(1)+both; T[al]+=rng.exponential(size=len(al))/tot
        z=rng.random(len(al))*tot; w=np.where(z<r[:,0],0,np.where(z<r.sum(1),1,2)); k=w<2; ii=al[k]; ww=w[k]
        cur=f[ii,ww]; f[ii,ww]=np.where(cur==0,rng.choice(ls,size=len(ii),p=c/ct),0); al=ii
    print("3 l=%g simulated %.4f +- %.4f, formula %.4f"%(l0,T.mean(),T.std()/N**.5,float(Phi([F(1,2),F(2)],[F(2,5),F(7,10)],A,u,F(l0)))))
x,w=np.polynomial.legendre.leggauss(400); x=(x+1)/2; w=w/2; m=x**2; wm=w*2*x*3*np.sqrt(m) # mu=3 sqrt(m) dm on (0,1), K=6
k=1/(m[:,None]+m); h=k@wm; K=(wm/m).sum(); ct=wm.sum()
S=K+(wm*h/m).sum(); A=1+2*S  # (2c+1)A=1+2(S+cA)
v=np.full(400,A); n=0
while True:
    nv=1/m+(A+k@(wm*v))/(1+h); n+=1; assert (nv>=v*(1-1e-12)).all() and (np.diff(nv)<0).all()
    if abs(nv/v-1).max()<1e-12: break
    v=nv
print("4 K=%.4f c=%.4f A=%.4f iterations %d, all decreasing; int u = %.6f predicted %.6f"%(K,ct,A,n,wm@v,S+ct*A))
