"""Independent exact recheck of the counterexample (reviewer, part PROOF)."""
import itertools as I, sympy as S
R=range(3); H=S.Rational(1,2)
def a(i,j,k,l):
    if (i,j)==(k,l): return S.Integer({0:1,1:2,2:0}[(j-i)%3])
    return -H if (i==j and k==l) or (i==l and j==k) else S.Integer(0)
x=S.symbols('x1:4'); y=S.symbols('y1:4'); Q=list(I.product(R,repeat=4))
b=lambda i,j,k,l:2*((i,j)==(k,l))-a(i,j,k,l)
assert all(a(i,j,k,l)==a(k,j,i,l)==a(k,l,i,j) for i,j,k,l in Q)
assert all(a(*q)<=0 for q in Q if q[:2]!=q[2:]) and all(b(*q)>=0 for q in Q)
C=S.expand(sum(a(i,j,k,l)*x[i]*x[k]*y[j]*y[l] for i,j,k,l in Q))
print("C =",C)
def key(a,b,c,p,q,r): return (a*p-b*q+c*r)**2+2*(c*p-a*r)**2+2*(b*r)**2+2*a**2*(q**2-r**2)
for s in R:   # the identity and both cyclic shifts used in Lean
    o=[(s+t)%3 for t in R]
    assert S.expand(key(*[x[t] for t in o],*[y[t] for t in o])-C)==0
# M-eigenvector equations of B at (e1,e3), lambda=2
ex,ey=(1,0,0),(0,0,1)
assert all(sum(b(i,j,k,l)*ey[j]*ex[k]*ey[l] for j in R for k in R for l in R)==2*ex[i] for i in R)
assert all(sum(b(i,j,k,l)*ex[i]*ex[k]*ey[l] for i in R for k in R for l in R)==2*ey[j] for j in R)
# Not SOS: general Gram matrix G (9x9 symmetric) of C
G={}
for p,q in I.combinations_with_replacement(list(I.product(R,R)),2):
    G[p,q]=G[q,p]=S.Symbol('g%d%d_%d%d'%(p+q))
P=S.expand(sum(G[p,q]*x[p[0]]*y[p[1]]*x[q[0]]*y[q[1]] for p in I.product(R,R) for q in I.product(R,R))-C)
sol=S.solve(S.Poly(P,*x,*y).coeffs(),list(set(G.values())),dict=True)[0]
g=lambda p,q:G[p,q].subs(sol)
for p in [(0,2),(1,0),(2,1)]: assert g(p,p)==0     # so these rows vanish if G is PSD
van={G[p,q] for p in [(0,2),(1,0),(2,1)] for q in I.product(R,R)}
M=S.Matrix(3,3,lambda i,k:g((i,i),(k,k)))
# rows vanish: g(ij,ji)=0 for i!=k since one of (i,k),(k,i) is a vanishing row
eqs=[S.expand(M[i,k]+g((i,k),(k,i)))for i,k in I.combinations(R,2)]
print("g(ii,kk)+g(ik,ki) =",eqs)
N=S.Matrix(3,3,lambda i,k:1 if i==k else -1)
assert eqs==[-1]*3 and [g((i,i),(i,i)) for i in R]==[1]*3
print("diagonal block",N.tolist(),"eigenvalues",N.eigenvals(),"1^T N 1 =",sum(N))
# substitution values used in Lean's polarisation step
for (i,k) in [(0,1),(1,2),(0,2)]:
    for sg in (1,-1):
        v=[0]*3; v[i]=1; v[k]=sg
        assert C.subs(dict(zip(x+y,v+v)))==2
print("ALL OK")
