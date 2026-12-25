"""Numerical tests of the main lemmas used in writeup.md (random sampling; not a proof)."""
import numpy as np, sympy as sp
from fractions import Fraction as Fr
from itertools import combinations_with_replacement as cwr
rng=np.random.default_rng(0)
# Lemma 3 (circle): g in conv of 3 unit vectors w -> min |w_j+w_k-g|<=1 over j<=k
worst=0
for _ in range(200000):
    t=rng.uniform(0,2*np.pi,3) if rng.random()<.7 else rng.normal(0,.5,3)
    w=np.c_[np.cos(t),np.sin(t)]; nu=rng.dirichlet([rng.choice([.2,1])]*3); g=nu@w
    worst=max(worst,min(np.hypot(*(w[i]+w[j]-g)) for i in range(3) for j in range(i+1,3)))
print("circle lemma, max of min (must be <=1):",worst)
# Lemma 4 (edge): f shallow; g1,g2 (lateral t1<t2) both within 1 of (c,0), at least one deep, T(f+g1)<=0<=T(f+g2) -> one sum within 1 of (0,2h)
worst=0;cnt=0
N=4000000
h=rng.uniform(0,.5,N);c=np.zeros(N)
df=rng.uniform(0,1,N)*2*h*(rng.random(N)<.8)
def pt(deep):
    lo=np.where(deep,2*h,0);hi=np.where(deep,1,2*h)
    d=lo+(hi-lo)*rng.choice([0,.02,.5,1],N)*rng.random(N); W=np.sqrt(1-np.minimum(d,1)**2)
    return (W*np.where(rng.random(N)<.6,1,rng.random(N))*rng.choice([-1,1],N)),d
k=rng.integers(0,3,N)
l1,d1=pt(k!=1);l2,d2=pt(k!=2)
tf=-(l1+(l2-l1)*rng.choice([0,1,.5],N)); tf+=rng.uniform(-1,1,N)*(l2-l1)*.5
ok=(l1<=l2)&(tf+l1<=0)&(tf+l2>=0)
m=np.minimum(np.hypot(tf+l1,df+d1-2*h),np.hypot(tf+l2,df+d2-2*h))
print("edge lemma, samples",ok.sum()," max of min (must be <=1):",m[ok].max())
# Lemma 2 S(m): final constants
s=lambda m:Fr(m,2*m-1)
for m_ in range(3,60): assert (m_-1+s(m_))**2+Fr(m_+1,m_)**2<=m_**2
assert (1+s(2))**2+(3*Fr(368,1000))**2<=4
# n=3, remaining range: Q(j,h)=j^3+h j^2-j+2h^2+h^3>0 for h>=.368, j>=0
h0=sp.Rational(368,1000);j=sp.symbols('j',real=True);Q=j**3+h0*j**2-j+2*h0**2+h0**3
r=[z for z in sp.real_roots(sp.diff(Q,j)) if z>0]; print("min Q:",[sp.N(Q.subs(j,z)) for z in r])
# S(2) and S(3) tested directly on random finite A: top face F (depth 0) plus points below; covering radius of F estimated by sampling
def S(m,trials):
    bad=0;top=0
    for _ in range(trials):
        nv=m+1+rng.integers(0,3); L=np.exp(rng.uniform(-1,1.5))
        V=np.c_[rng.normal(size=(nv,m))*L,np.zeros(nv)]
        q=rng.integers(1,6)
        P=rng.dirichlet(np.ones(nv),q)@V; P[:,:m]+=rng.normal(size=(q,m))*.3*L; P[:,m]=rng.uniform(0,L,q)*rng.choice([.1,1])
        A=np.r_[V,P]
        Z=np.r_[rng.dirichlet(np.ones(nv),3000),rng.dirichlet(np.ones(nv)*.15,6000)]@V
        D=np.sqrt(((Z[:,None]-A[None])**2).sum(-1)).min(1).max()*1.0
        A=A/D; Z=Z/D
        idx=np.array(list(cwr(range(len(A)),m))); Sm=A[idx].sum(1)
        cmax=(m+1)/m if m>2 else 1.104
        for y in Z[rng.integers(0,len(Z),60)]:
            for c in (cmax*.3,cmax*.7,cmax):
                t=m*y.copy(); t[m]=c
                v=np.sqrt(((Sm-t)**2).sum(1)).min()/m
                top=max(top,v)
    return top
print("S(2) max ratio (<=1 up to sampling error):",S(2,1500)); print("S(3):",S(3,400))
