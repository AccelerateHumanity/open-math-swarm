# A: fibre formula vs direct 2D quadrature with the half-plane kernel -1/(pi (z-conj w)^2)
import numpy as np, time
from mpmath import mp, mpf, quad, exp, polyfit
gl,wl=np.polynomial.legendre.leggauss(60)
def F(y): return np.where(y<1,1+2*y,0)
def Phi(a):
    y=(gl+1)/2; return np.sum(wl/2*(1+2*y)*np.exp(-a*y))
h=lambda z:1/(1-1j*z)**2      # hhat(t)=t e^{-t}
z0=0.3+0.7j
x=np.arange(-400,400,0.005)
for s in(-2,-1,0,1,3):
    tot=0
    for yy,w in zip((gl+1)/2,wl/2):
        W=x+1j*yy
        tot+=w*(1+2*yy)*np.sum(np.exp(1j*s*x)*h(W)*(-1/np.pi)/(z0-W.conj())**2)*0.005
    a=max(s,0); T=np.linspace(a,a+60,12001); 
    v=np.array([2*t*Phi(2*t-s)*(t-s)*np.exp(-(t-s)) for t in T])*np.exp(1j*T*z0)
    dt=T[1]-T[0]; fib=dt/3*(v[0]+v[-1]+4*v[1:-1:2].sum()+2*v[2:-1:2].sum())
    print("A s=%d direct=%s fibre=%s"%(s,np.round(tot,7),np.round(fib,7)))
# B: extrapolate S_ik from theta in (0,1) to theta<0, compare with j=0 term + shifted series
mp.dps=50
def P(s,a,c): # Laplace transform of r^{|s|} (c+s/7) 1_{[0,1]}(y) + r^{|s|} e^{-y}
    r=mpf(1)/3**abs(s); return r*((c+mpf(s)/7)*(1-exp(-a))/a+1/(a+1))
def S(i,k,th,j0=0):
    t=lambda j:th+j
    return sum(P(i-j,t(i)+t(j),mpf(2))*2*t(j)*P(j-k,t(j)+t(k),mpf(-1)) for j in range(j0,70))
N=40
nodes=[(1+mp.cos(mp.pi*(2*m+1)/(2*N)))/2 for m in range(N)]
def ext(i,k,th):
    vals=[S(i,k,n) for n in nodes]; r=mpf(0)
    for a in range(N):
        l=mpf(1)
        for b in range(N):
            if a!=b: l*=(th-nodes[b])/(nodes[a]-nodes[b])
        r+=l*vals[a]
    return r
for i,k in((1,1),(1,2),(3,2)):
    th=mpf('-0.15')
    term=P(i,2*th+i,mpf(2))*2*th*P(-k,2*th+k,mpf(-1))
    print("B",i,k,mp.nstr(ext(i,k,th),15),mp.nstr(term+S(i-1,k-1,th+1),15),"j=0 term",mp.nstr(term,8))
