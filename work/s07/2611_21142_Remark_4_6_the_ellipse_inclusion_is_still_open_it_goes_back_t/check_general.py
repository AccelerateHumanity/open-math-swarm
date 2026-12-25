# general check: zeros of U_n(z/a)-w U_n(ik/a), criterion |U_n(ik/a)|>=n+1 (n even), always n odd
import numpy as np
from numpy.polynomial import polynomial as P
def U(n):
    a,b=np.array([1.]),np.array([0,2.])
    if n==0:return a
    for _ in range(n-1): a,b=b,P.polysub(P.polymulx(b)*2,a)
    return b
bad=0
for n in range(1,15):
  for kap in [.05,.1,.2,.3,.5,.7,.72,1,2]:   # a=1
    u=U(n); c=P.polyval(1j*kap,u); worst=-9;wr=-9
    for w in np.linspace(0,2*np.pi,721):
      p=u.astype(complex).copy(); p[0]-=np.exp(1j*w)*c
      r=P.polyroots(p); m=(r.real**2/(1+kap**2)+r.imag**2/kap**2-1).max()
      worst=max(worst,m)
      if abs(np.sin(w))<1e-9: wr=max(wr,m)
    pred=(n%2==1) or abs(c)>=n+1
    obs=worst<1e-6
    if pred!=obs or wr>1e-6: bad+=1; print("MISMATCH",n,kap,abs(c),worst,wr)
print("bad",bad)
