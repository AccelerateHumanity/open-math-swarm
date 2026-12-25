# Independent check of every clause of Swarm.Statement, from det(A(P_n)-zI) and the closed formula of the paper.
import sympy as sp, mpmath as mp
mp.mp.dps=80
z=sp.symbols('z')
def closed(n): return sp.expand(sum((-1)**(n+k)*sp.binomial(n-k,k)*z**(n-2*k) for k in range(n//2+1)))
for n in range(1,9):
    A=sp.Matrix(n,n,lambda i,j:1 if abs(i-j)==1 else 0)
    assert sp.expand((A-z*sp.eye(n)).det(method='berkowitz')-closed(n))==0
print("det = closed formula, n<=8")
eps=mp.mpf(10)**-40; sig={}; s5=mp.sqrt(5)
for n in range(1,41):
    P=sp.Poly(closed(n)-sp.fibonacci(n+1),z)
    assert sp.gcd(P,P.diff()).degree()==0            # exact: n distinct roots
    real=sp.count_roots(P); assert real==(2 if n%2==0 else 1)   # exact Sturm count
    if n%2: assert sp.count_roots(P,None,0)==1 and P.eval(0)!=0
    r=mp.polyroots([mp.mpf(int(c)) for c in P.all_coeffs()],maxsteps=2000,extraprec=600)
    assert all(abs(mp.im(a))<=1+eps and abs(mp.re(a))<=s5+eps for a in r)
    M=mp.matrix(max(n,6),6)
    for i,a in enumerate(r):
        x,y=mp.re(a),mp.im(a)
        for j,v in enumerate([x*x,x*y,y*y,x,y,1]): M[i,j]=v
    S=mp.svd_r(M,compute_uv=False); sig[n]=min(S)
print("clauses 3,4,5, sqrt5, distinct: ok for 1<=n<=40")
print("smallest singular value of conic system (0 = a conic exists):")
print({n:mp.nstr(v,3) for n,v in sig.items()})
