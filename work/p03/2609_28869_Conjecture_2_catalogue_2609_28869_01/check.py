"""Sanity checks for the write-up (sympy).
(1) sign of S -> g S g^T on Sym^2(R^m) is det(g)^(m+1) for g in GL_m(Z).
(2) m=2: the boundary is a single circle orbifold B(Z)\\R, so H^p_bd(V)=H^p(B(Z),V).
    For V=Sym^n (x) det^k: dim H^p_bd(V) = dim H^(1-p)_bd(V (x) det), and H^2_bd = 0."""
import random
from sympy import Matrix, eye, zeros, binomial, Rational, symbols, Poly
def symsq(g):
    m=g.shape[0]; idx=[(i,j) for i in range(m) for j in range(i,m)]
    M=zeros(len(idx))
    for c,(i,j) in enumerate(idx):
        E=zeros(m); E[i,j]=1; E[j,i]=1
        R=g*E*g.T
        for r,(a,b) in enumerate(idx): M[r,c]=R[a,b]
    return M
random.seed(1)
for m in range(1,6):
    for t in range(20):
        g=eye(m); g[0,0]=random.choice([1,-1])
        for _ in range(6*(m>1)):
            i,j=random.sample(range(m),2); e=eye(m); e[i,j]=random.randint(-2,2); g=g*e
        assert symsq(g).det()==g.det()**(m+1)
print("orientation character det^(m+1): ok for m=1..5")
x,y=symbols('x y')
def rep(g,n,k):
    a,b,c,d=g; M=zeros(n+1)
    for j in range(n+1):
        p=Poly((a*x+c*y)**(n-j)*(b*x+d*y)**j,x,y)
        for i in range(n+1): M[i,j]=p.coeff_monomial(x**(n-i)*y**i)
    return M*(a*d-b*c)**k
def fixed(ms):          # dim of common kernel of (g-1)
    A=Matrix.vstack(*[g-eye(g.shape[0]) for g in ms]); return A.shape[1]-A.rank()
def h(n,k):
    T=rep((1,1,0,1),n,k); c=rep((-1,0,0,-1),n,k); e=rep((1,0,0,-1),n,k)
    I=eye(n+1)
    h0=fixed([T,c,e])
    # H^1(<T>,V)=V/(T-1)V; c acts by c, e acts by -e (since e T e^-1 = T^-1). Coinvariants of the finite group:
    R=Matrix.hstack(T-I,c-I,-e-I); h1=n+1-R.rank()
    return h0,h1
for n in range(9):
    for k in range(2):
        a=h(n,k); b=h(n,k+1); assert a[0]==b[1] and a[1]==b[0]; print("Sym^%d det^%d"%(n,k),"(h0,h1) =",a,"; twisted by det:",b)
