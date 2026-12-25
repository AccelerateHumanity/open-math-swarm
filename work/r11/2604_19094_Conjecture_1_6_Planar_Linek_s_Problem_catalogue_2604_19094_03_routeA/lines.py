import numpy as np,sys
from math import gcd
H=int(sys.argv[1]); T=np.array([list(map(int,l.split()[:4])) for l in open('/root/lab/tmp/pl/g9.txt')],dtype=np.int64)
p,q,r,s=T.T; D=abs(p*s-q*r)
ok=(D>1); T=T[ok];p,q,r,s=T.T;D=D[ok]
def b0(x,y): # u=(x,-y) or (-x,y) general: solve X a + Y b=1, pick b0 in [0,|X|)
    pass
rng=np.random.default_rng(1)
for x in range(1,H+1):
  for y in range(1,3*H+1):
    if gcd(x,y)>1: continue
    for sg in (1,-1):
      X,Y=sg*x,-sg*y
      U=X*p+Y*r; V=X*q+Y*s
      k=(U*V<0)&(abs(U)<=H)&(abs(V)<=3*H)
      if not k.any(): continue
      u,v,P,Q,R,S,DD=[z[k] for z in (U,V,p,q,r,s,D)]
      # membership of random s on line: s'=adj(M)s/det integral
      b=rng.integers(10**8,10**9,2000)
      if x>1:
        b0=(sg*pow(Y%x,-1,x))%x if x>1 else 0
        # X a = 1 - Y b
        b=b-b%x+ next(t for t in range(x) if (1-Y*t)%x==0)
      a=(1-Y*b)//X
      cov=np.zeros(len(b),bool); first=0
      for i in range(len(P)):
        cov|= ((S[i]*a-Q[i]*b)%DD[i]==0)&((P[i]*b-R[i]*a)%DD[i]==0)
      print((X,Y),'maps',len(P),'sum1/D %.2f'%(1/DD).sum(),'minD',sorted(set(DD))[:6],'cov %.3f'%cov.mean())
