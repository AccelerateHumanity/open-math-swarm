# Independent recheck of the steps of the proof (own code, not check.py).
from fractions import Fraction as F
import math, numpy as np
from mpmath import mp, mpf, quad, log, pi, euler, zeta
def sig(n): return sum(d for d in range(1,n+1) if n%d==0)
def G(x):  # G(1/x) as a function of x = 1/t
    f=x-math.floor(x); return f*(1-f)
T=S=F(0)
for N in range(1,201):
    T+=F(sig(N),N); S+=T
    assert T==sum(F(N//k,k) for k in range(1,N+1))
    assert S==sum(F((N//k)*(N+1),k)-F((N//k)*(N//k+1),2) for k in range(1,N+1))
    H2=sum(F(1,k*k) for k in range(1,N+1)); H=sum(F(1,k) for k in range(1,N+1))
    assert S==F(N*N,2)*H2-F(N,2)*H+sum(G(F(N,k)) for k in range(1,N+1))/2+T
print("exact identities ok for N<=200")
mp.dps=30
for m in range(1,8):
    v=quad(lambda t:(1/t-m)*(m+1-1/t),[mpf(1)/(m+1),mpf(1)/m])
    assert abs(v-(-2+(2*m+1)*log(mpf(m+1)/m)))<1e-20
K=10**5
print("int_G partial",-2*K+(2*K+1)*log(mpf(K+1))-2*mp.loggamma(K+1),"limit",2-log(2*pi))
mu=euler/2+log(24*zeta(2))/4-zeta(2)/2
assert abs(mu-(euler+log(2*pi)-zeta(2))/2)<1e-25
assert abs(-mpf(1)/2-zeta(2)/2-euler/2+(2-log(2*pi))/2+zeta(2)-mpf(1)/2+mu)<1e-25
print("-mu",-mu)
X=3*10**6
s=np.zeros(X+1)
for d in range(1,X+1): s[d::d]+=1.0/d
M=np.arange(1,X+1,dtype=np.float64)
d=np.cumsum(s[1:].astype(np.longdouble))-np.longdouble(str(zeta(2)))*M+0.5*np.log(M)
c=np.cumsum(d)
for N in (10**3,10**4,10**5,10**6,X):
    k=np.arange(1,N+1); r=N%k
    print(N,"avg d",float(c[N-1]/N),"mean G",float(np.mean((r/k)*(1-r/k))))
