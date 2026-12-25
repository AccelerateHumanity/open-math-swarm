# arXiv 2609.09366: (a) Conj 2.12 test, profile g(x)=c0+c1 x on (0,1) with diagonal value g(1)=D
# (b) Conj 7.12 counterexample: kernel K(n,k)=(n^2+k)/(n^2+n) with column 1 replaced so that A0(n)=n^-3
from mpmath import mp, mpf
mp.dps=60
def run(G,beta,N,hom=False):
    a=[];A=[];s=mpf(0)
    for n in range(1,N+1):
        r=(mpf(1) if n==1 else mpf(0)) if hom else mpf(n)**(-beta)
        t=sum(a[k-1]*G(n,k) for k in range(1,n))
        an=(r-t)/G(n,n); a.append(an); s+=an; A.append(s)
    return A
N=700; pts=[100,200,400,700]
for D in (1.5,10):
  g=lambda n,k,D=D: mpf(D) if k==n else 1+mpf(k)/(2*n)
  for b in (0.3,0.6,1.0,2.0):
    A=run(g,b,N); print('2.12 affine c0=1,c1=1/2, g(1)=',D,'beta',b,[float(A[p-1]*mpf(p)**b) for p in pts])
K=lambda n,k: mpf(n*n+k)/(n*n+n)
d=[mpf(1)]+[mpf(k)**-3-mpf(k-1)**-3 for k in range(2,N+1)]
col=[None,mpf(1)]+[-sum(d[k-1]*K(n,k) for k in range(2,n+1)) for n in range(2,N+1)]
Gp=lambda n,k: col[n] if k==1 else K(n,k)
A0=run(Gp,0,N,hom=True); print('A0*n^3',[float(A0[p-1]*p**3) for p in pts])
for b in (1.0,1.8,2.0,2.3,2.8,4):
    A=run(Gp,b,N); print('7.12 G\' beta',b,'n^b A',[float(A[p-1]*mpf(p)**b) for p in pts],'n^2 A',[float(A[p-1]*p*p) for p in pts])
