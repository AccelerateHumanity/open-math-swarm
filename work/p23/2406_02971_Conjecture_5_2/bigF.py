import numpy as np, math, sys
def logF(w,x):
    w=np.array(w); n=len(w); prev=np.ones(n+1); ls=0.0
    for i in range(1,n+1):
        eq=(w==w[i-1]).astype(float)
        # cur[j]=prev[j]+cur[j-1]-prev[j-1]+eq*x*prev[j-1]  -> cur[j]-cur[j-1]=d[j]
        d=prev[1:]-prev[:-1]+eq*x*prev[:-1]
        cur=np.empty(n+1); cur[0]=math.exp(-ls) if ls<700 else 0.0
        cur[1:]=cur[0]+np.cumsum(d)
        m=cur[n]; cur/=m; ls+=math.log(m); prev=cur
    return ls
for n in [500,1000,2000]:
  for p in ['0011','000111','0001100111','01']:
    w=[int(c) for c in (p*n)[:n]]
    print(n,p,max((round(math.exp(logF(w,x)/n)/(1+x),4),x) for x in [0.45,0.5,0.55,0.6]))
