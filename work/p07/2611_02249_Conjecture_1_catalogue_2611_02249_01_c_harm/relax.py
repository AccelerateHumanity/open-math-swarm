import numpy as np
rng=np.random.default_rng(1); mn=9;arg=None
for it in range(300):
  N=200000
  C=1.3763+rng.exponential(1,N)*rng.choice([.1,1,10,100]); M=(C*C-1)/(2*C)
  g=M*rng.random(N)**rng.choice([.2,1,3]);x=M*rng.random(N)**rng.choice([.2,1,3]);t=(g+C)*rng.random(N)**rng.choice([.3,1,4])
  z=rng.standard_normal(N)*C*C*10.**rng.uniform(-4,1,N)
  E=C*C+1;L=C*C-g*g+g*t;k=E/(C*C-x*x)
  A=[g*t*(L*L+t*t),-4*g*x*k*t*t*z,k*z*z*(L*L-E*g*t-t*t+4*g*k*x*x*t),2*x*k*k*(t+g*E)*z**3,k*k*E*z**4]
  P=sum(A);r=P/sum(map(abs,A)); i=r.argmin()
  if r[i]<mn: mn=r[i];arg=(C[i],g[i],x[i],t[i],z[i]);print(mn,arg,(A[2]/z**2/L**2/k).min())
