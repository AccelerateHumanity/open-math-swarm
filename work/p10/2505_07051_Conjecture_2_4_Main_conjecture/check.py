# Checks the exact identity (exact rationals), the constant, and each limit numerically.
from fractions import Fraction as F
import numpy as np, math
def sig(n): return sum(d for d in range(1,n+1) if n%d==0)
s=t=F(0)
for N in range(1,121):
    t+=F(sig(N),N); s+=t
    T=sum(F(N//k,k) for k in range(1,N+1)); assert T==t
    g=lambda k:(F(N,k)-N//k)*(1-F(N,k)+N//k)
    assert s==sum(F(N*N,2*k*k)-F(N,2*k)+g(k)/2 for k in range(1,N+1))+T
print("identity exact for N<=120")
z=math.pi**2/6; ga=0.57721566490153286
mu=ga/2+math.log(24*z)/4-z/2
X=10**7
a=np.zeros(X+1)
for k in range(1,X+1):
    if k>X//50: break
    a[k::k]+=1/k
for j in range(1,51): # n=j*k with k>X//50
    k=np.arange(X//50+1,X//j+1); a[j*k]+=1/k
M=np.arange(1,X+1,dtype=float)
d=np.cumsum(a[1:])-z*M+np.log(M)/2
c=np.cumsum(d)
print("-mu",-mu,"(g+ln2pi-z)/2",(ga+math.log(2*math.pi)-z)/2)
for N in [10,100,1000,10**4,10**5,10**6,10**7]:
    k=np.arange(1,N+1,dtype=np.int64); x=N/k; f=(N%k)/k
    print(N,c[N-1]/N,"G",(f*(1-f)).sum()/N,"->",2-math.log(2*math.pi),"tail",N*(z-(1/(k*1.0)**2).sum()))
