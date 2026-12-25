# exact checks for writeup.md
import sympy as sp, numpy as np, random
from fractions import Fraction as Fr
def lap(n,E,w):
    L=sp.zeros(n)
    for (i,j),c in zip(E,w): L[i,i]+=c;L[j,j]+=c;L[i,j]-=c;L[j,i]-=c
    return L
E=[(a,2+i) for a in (0,1) for i in range(3)]
print(lap(5,E,[1]*6).eigenvals(), lap(5,E,[5]*3+[12]*3).eigenvals())
# K_{2,m} characteristic polynomial
x,s=sp.symbols('x s')
for m in range(3,7):
    E=[(a,2+i) for a in (0,1) for i in range(m)]
    p=lap(m+2,E,[s]*m+[1]*m).charpoly(x).as_expr()
    assert sp.expand(p-x*(x-s-1)**(m-1)*(x**2-(m+1)*(s+1)*x+m*(m+2)*s))==0
# certificate on C4+pendant: order v,a,1,2,b, coordinates P,r_ab,r_12,xbar,ybar
def quad(u):
    v,a,p,q,b=u; n=sum(t*t for t in u); assert sum(u)==0
    return [Fr(-c,n) for c in (v*a+v*p+v*q+v*b, v*b+a*b, p*q, v*p+v*q+a*p+a*q, p*b+q*b)]
A,B=quad((4,1,-4,0,-1)),quad((1,0,-1,3,-3))
lhs=[Fr(17,37)*a+Fr(20,37)*b+Fr(1,148)*t+Fr(3,296)*q for a,b,t,q in zip(A,B,[0,-1,0,1,-1],[0,-2,-2,2,2])]
print('certificate difference',[l-Fr(45,148)*Fr(c,5) for l,c in zip(lhs,[4,2,1,4,2])])
# numerical sanity: F<=148/45 on random C4+pendant; double star S(2,2): F<10/3 and 1/l2>=.3tr+.05 r0
def spec(n,E,w):
    L=np.zeros((n,n))
    for (i,j),c in zip(E,w): L[i,i]+=c;L[j,j]+=c;L[i,j]-=c;L[j,i]-=c
    return np.linalg.eigvalsh(L)[1:]
rng=np.random.default_rng(3); m1=0;m2=0;mn=9
for _ in range(40000):
    l=spec(5,[(0,1),(1,2),(1,3),(4,2),(4,3)],np.exp(rng.normal(size=5)*1.5)); m1=max(m1,l[0]*sum(1/l))
    w=np.exp(rng.normal(size=5)*.5); w[0]*=20
    l=spec(6,[(0,1),(0,2),(0,3),(1,4),(1,5)],w); m2=max(m2,l[0]*sum(1/l)); mn=min(mn,1/l[0]-.3*sum(1/l)-.05/w[0])
print(m1,'<=',148/45,';',m2,'<',10/3,'; min slack',mn)
