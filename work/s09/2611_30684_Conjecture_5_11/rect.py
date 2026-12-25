# checks (1) the two cited identities of the paper, (2) the rectangle theorem: block determinant = +-det(shifted tau)/D
import sys; sys.argv=['x','5','3']
exec(open('full.py').read().split("if __name__")[0])
import itertools
L=11
p=table(L)
def cs(f,k): return F(f.n.compose(A,C*q**k,q),f.d.compose(A,C*q**k,q))
def br(m): return sum((q**i for i in range(m)),one*0)
nu=[[Z]*(L+3) for _ in range(L+1)]
nu[0][0]=I
for n in range(1,L+1):
    for k in range(n%2,n+1,2):
        nu[n][k]=(nu[n-1][k-1] if k else Z)+(lam(k+1)*nu[n-1][k+1] if k+1<=n-1 else Z)
def eq(f,g): return f.n*g.d==g.n*f.d
def tau(n,k):
    if n<k or (n-k)%2: return one*0
    f=nu[n][k]; x=one
    for i in range((n-k)//2): x=x*(1-A*C*q**(2*k+1+2*i))
    y,r=divmod(f.n*x,f.d); assert r==0; return y
T={(n,k):tau(n,k) for n in range(L+1) for k in range(n+1)}
for n in range(1,L+1):
    for k in range(n%2,n+1,2):
        rhs=(T[n-1,k-1].compose(A,C*q**2,q) if k else one*0)+(br(k+1)*(1+A*q**k)*(1+C)*T[n-1,k+1] if k+1<=n-1 else one*0)
        assert T[n,k]==rhs
        eta=F(C*(1+A*q**k)*(1+A*q**(k+1))*(1-q)*br(k+1)*br(k+2),(1-A*C*q**(2*k+1))*(1-A*C*q**(2*k+3)))
        assert eq(cs(nu[n][k],2),nu[n][k]+(eta*nu[n][k+2]).neg())
print('identities ok to n =',L)
def det(M):
    m=len(M); 
    if m==0: return I
    t=Z
    for i in range(m):
        if M[i][0].n: 
            x=M[i][0]*det([r[1:] for j,r in enumerate(M) if j!=i]); t=t+(x if i%2==0 else x.neg())
    return t
cnt=0
for par in (0,1):
  for a in range(1,6):
    for m in range(1,6):
      if 2*(a+m-1)+par>L: continue
      for k in range(a):
        S=list(range(k))+list(range(k+m,a+m))
        E=det([[p[2*u+par].get(2*j+par,Z) for j in range(a)] for u in S])
        kmax=k+m-1
        N=det([[F(T.get((2*r+par,2*c+par),one*0).compose(A,C*q**(2*(kmax-c)),q)) for c in range(k,k+m)] for r in range(a,a+m)])
        assert N.d==1
        n,_=norm(E); assert n==N.n or n==-N.n,(par,S); assert min(int(x) for x in N.n.coeffs())>0
        # denominator: prod over rows (ACq^{2par+1};q^2)_{r+kmax} / prod over cols (..)_{c+kmax}
        poch=lambda M: [2*par+1+2*i for i in range(M)]
        num=[e for r in range(a,a+m) for e in poch(r+kmax)]
        for c in range(k,k+m):
            for e in poch(c+kmax): num.remove(e)
        D=one
        for e in num: D=D*(1-A*C*q**e)
        assert eq(E,F(N.n,D)) or eq(E,F(-N.n,D)); cnt+=1
print('rectangle theorem checked on',cnt,'cases')
