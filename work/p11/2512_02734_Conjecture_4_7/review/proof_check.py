"""Independent exact re-check of the disproof (sympy only)."""
import sympy as sp, itertools as it, random
R=sp.Rational; x=sp.symbols('x0:3'); y=sp.symbols('y0:3')
sm=lambda v:sum(v); n2=lambda v:sum(t*t for t in v)
Q=n2(x)*n2(y)-R(1,9)*sm(x)**2*sm(y)**2
# 1 coefficients, monic, symmetric
po=sp.Poly(sp.expand(R(9,8)*Q),*x,*y)
mon=sp.expand(sum(x[i]*y[j]*x[k]*y[l]*(1 if i==k and j==l else R(-1,8)) for i,j,k,l in it.product(range(3),repeat=4)))
print("9Q/8 is monic form a=b=c=-1/8:",sp.expand(po.as_expr()-mon)==0)
print("symmetric:",all(sp.expand(Q.subs(dict(zip(v,[v[s] for s in p])),simultaneous=True)-Q)==0 for v in(x,y) for p in it.permutations(range(3))))
# 2 PSD certificate: 9Q = d(x)*3|y|^2 + (sum x)^2 d(y), d(v)=3|v|^2-(sum v)^2 = sum of squared differences
d=lambda v:sum((v[i]-v[j])**2 for i,j in((0,1),(0,2),(1,2)))
print("PSD certificate:",sp.expand(9*Q-3*d(x)*n2(y)-sm(x)**2*d(y))==0)
# 3 orthogonal change of variables and six squares
W=sp.Matrix([[1/sp.sqrt(3)]*3,[1/sp.sqrt(2),-1/sp.sqrt(2),0],[1/sp.sqrt(6),1/sp.sqrt(6),-2/sp.sqrt(6)]])
print("W orthogonal:",sp.simplify(W*W.T)==sp.eye(3))
P=sp.expand(n2(x)*n2(y)-x[0]**2*y[0]**2)
X=W.T*sp.Matrix(x);Y=W.T*sp.Matrix(y)
print("Q in new coordinates = |x|^2|y|^2-x0^2y0^2:",sp.simplify(sp.expand(Q.subs(dict(zip(x+y,list(X)+list(Y))),simultaneous=True))-P)==0)
six=[x[0]*y[1],x[0]*y[2],x[1]*y[0]-x[2]*y[1],x[2]*y[0]+x[1]*y[1],x[1]*y[2],x[2]*y[2]]
print("six squares:",sp.expand(P-sum(f*f for f in six))==0)
# 4 relations for c_ij, built from scratch from the coefficients of P with the normal form of the four vectors
p,q,p1,q1,r,r1,s,s1=v=sp.symbols('p q p1 q1 r r1 s s1')
E=sp.eye(5); c={(0,0):sp.zeros(1,5),(0,1):E[0,:],(0,2):E[1,:],(1,0):E[2,:],(2,0):E[3,:]}
c[1,1]=sp.Matrix([[0,p,0,q,r]]);c[1,2]=sp.Matrix([[-p,0,0,q1,r1]])
c[2,1]=sp.Matrix([[0,p1,-q,0,s]]);c[2,2]=sp.Matrix([[-p1,0,-q1,0,s1]])
F=sum((x[i]*y[j]*c[i,j] for i in range(3) for j in range(3)),sp.zeros(1,5))
eqs=[e for e in sp.Poly(sp.expand((F*F.T)[0]-P),*x,*y).coeffs() if e!=0]
print("remaining equations:",eqs)
# real infeasibility: over C check, plus the real step s(s1^2+r1^2) in the ideal
G=sp.groebner(eqs,*v,order='grevlex')
print("s(s1^2+r1^2) in ideal:",G.contains(s*(s1**2+r1**2)))
print("Groebner basis over C:",G.exprs[:5])
# 5 case analysis used after the real step: every pair of products in {r,r1,s,s1} is zero
pr=[a*b for a,b in it.combinations((r,r1,s,s1),2)]
print("with those products zero, ideal is:",sp.groebner(eqs+pr,*v,order='grevlex').exprs)
# 6 independent route: all Gram matrices, on the whole facet (writeup section 2)
al,be,ga,t,u1,v1=sp.symbols('alpha beta gamma t u1 v1',nonzero=True)
def sk(i,j):
    M=sp.zeros(3);M[i,j]=1;M[j,i]=-1;return M
K=sp.kronecker_product; prm=[(0,1),(0,2),(1,2)]; D=sp.symbols('d0:9')
Dm=sum((D[3*i+j]*K(sk(*prm[i]),sk(*prm[j])) for i in range(3) for j in range(3)),sp.zeros(9))
print("row e0xe0 of the perturbation:",list(Dm[0,:]))
G0=sp.diag(0,be,be,al,ga,ga,al,ga,ga)
sub={D[0]:0,D[1]:0,D[3]:0,D[4]:0}
Gm=G0+Dm.subs(sub); I=[1,2,3,6]; J=[4,5,7,8]
A=Gm.extract(I,I);B=Gm.extract(I,J);C=Gm.extract(J,J)
print("4x4 pivot block diagonal:",A==sp.diag(be,be,al,al))
S=sp.simplify(C-B.T*A.inv()*B)
jj=sp.Matrix([[0,1],[-1,0]]);JJ=K(jj,jj)
uu=sp.Matrix([D[2],D[5]]);vv=sp.Matrix([D[6],D[7]])
print("free parameters",Gm.free_symbols)
print("S - (gamma I + t JxJ - I x vv^T/alpha - uu^T x I/beta):",
 sp.simplify(S-(ga*sp.eye(4)+D[8]*JJ-K(sp.eye(2),vv*vv.T)/al-K(uu*uu.T,sp.eye(2))/be)))
rho,sig=sp.symbols('rho sigma')
Ss=ga*sp.eye(4)+t*JJ-K(sp.eye(2),sp.diag(rho,0))-K(sp.diag(sig,0),sp.eye(2))
print("aligned S:",Ss)
# 7 facet eigenvalues in the monic parameters, and a full expansion
a,b,cc=sp.symbols('a b c')
co=lambda i,j,k,l:[[1,b],[a,cc]][i!=k][j!=l]
T=sp.Matrix(9,9,lambda m,n:co(m//3,m%3,n//3,n%3))
WW=K(W,W); print("Gram eigenvalues:",sp.simplify(WW*T*WW.T))
