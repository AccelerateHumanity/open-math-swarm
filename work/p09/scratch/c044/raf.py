# arXiv 2609.09366: tests of Conjecture 2.12 and 7.12 (counterexample candidates)
import numpy as np
from math import log
def solveA(G,r): # G lower-triangular kernel (n,k) 1-based arrays; returns partial sums
    N=len(r);a=np.zeros(N)
    for n in range(N): a[n]=(r[n]-G[n,:n]@a[:n])/G[n,n]
    return np.cumsum(a)
N=1600; n=np.arange(1,N+1,dtype=float); X=np.tril(n[None,:]/n[:,None]); L=np.tril(np.ones((N,N)))
ix=[99,199,399,799,1599]
print("2.12: g=1 on (0,1), g(1)=2")
G=L+np.eye(N)
for b in (-1,.5,2,5,8): print(b,(solveA(G,n**-b)*n**b)[ix])
print("2.12 stronger: g=1 on (0,1), g(1)=1/4 (no beta transparent)")
G=L-.75*np.eye(N)
print(solveA(G[:60,:60],n[:60]**-1.)[[9,19,39,59]])
# smooth profile: compound Poisson. u=-log x; mu=exp(-lam) sum lam^j/j! rho^{*j}; g(x)=mu([0,u])
def prof(lam=1.0,h=1e-3,U=9.0):
    u=np.arange(0,U,h); rho=np.zeros_like(u); m=(u>0.0)&(u<1.0)
    rho[m]=np.exp(-1/(u[m]*(1-u[m]))); rho/=rho.sum()
    f=np.fft.rfft(rho,4*len(u)); d=np.fft.irfft(np.exp(lam*(f-1)),4*len(u))[:len(u)]
    return u,np.cumsum(d)
u,F=prof()
g=np.interp(-np.log(np.where(X>0,X,1)),u+5e-4,F,right=1.0); g=np.tril(g)
u0=np.exp(-1.0); np.fill_diagonal(g,u0)
print("smooth g: g(1)=",u0," g(1/2)=",g[1,0])
M=lambda z:None
rho=np.diff(np.concatenate([[0],F]))
for b in (-1,.5,1,2,3,4):
    g_star=(np.exp(b*u)*rho).sum()  # int e^{bu} dmu
    print(b,'n^b A(n):',(solveA(g,n**-float(b))*n**b)[ix],'1/g*(b)=',1/g_star)
print("7.12: rational kernel with column 1 changed so that A0(n)=n^-3")
x,y=1.,2.
nn=n[:,None];kk=n[None,:]
R=np.tril((nn+kk+x)/(nn+kk+y)*(2*nn+y)/(2*nn+x))
a=np.diff(np.concatenate([[0],n**-3.0]))
G=R.copy(); G[1:,0]=-(R[1:,1:]@a[1:])
print('column1',G[[0,1,2,9,99,999],0],'min G',G[L>0].min(),'max',G.max())
e=np.zeros(N);e[0]=1
print('A0*n^3',(solveA(G,e)*n**3)[ix])
for b in (0.5,1.5,1.9,2.2,2.5,3,4): print(b,'n^b A',(solveA(G,n**-b)*n**b)[ix],'n^2 A',(solveA(G,n**-b)*n**2)[ix])
