# Row inequality of Lemma 1 near its tight region with 4e6 samples, reported with standard errors; and the real-sign failure
import numpy as np
rng=np.random.default_rng(5)
lo=9
for s in (.01,.1,.5,1,3,20):
  for n in (1,3,8):
    W=sum(np.sqrt(s/n)*np.exp(2j*np.pi*rng.random(1000000)) for _ in range(n)); 
    for p in (1.1,1.5,1.9):
      Y=abs(1+W)**p; z=(Y.mean()-(1+s)**(p-1))/(Y.std()/1000); lo=min(lo,z)
print("smallest (mean-bound)/stderr",lo)
N=40;Q=np.eye(N)-np.ones((N,N))/N   # real projection, e=1/N
import math
for m,k in ((40,4),(40,8)):
  G=np.linalg.qr(rng.normal(size=(m,k)))[0];P=np.eye(m)-G@G.T
  U=rng.choice([-1.,1.],size=(m,200000))
  for p in (1.5,1.8): 
    v=(abs(P@U)**p).sum(0); print("real iid signs ratio",m,k,p,v.mean()/(m-k),"+-",v.std()/447/(m-k))
