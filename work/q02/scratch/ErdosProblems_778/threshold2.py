# Lower the threshold: search parameters in floats, then certify every interval with exact rationals (threshold.survives).
from threshold import Nmax,survives
import json
def fl(N,k,r,g,t):
    M=float(N);D=1;eta=3-r;q=2*(1+1/g)/eta/(t+1)
    for i in range(k):
        M=((r-1)*(M-2-D)-M/g)/r-q*M;D+=t
        if M<1:return False
    return True
R=[2.7+.01*i for i in range(29)];G=[50,80,130,200,350,600,1000,3000];TT=[int(150*1.35**i) for i in range(16)]
cur=int(1.6e55);used=[]
for k in range(250,60,-1):
    while True:
        best=None
        for r in R:
            for g in G:
                if Nmax(k,r,g)<cur:continue
                for t in TT:
                    if not fl(cur,k,r,g,t):continue
                    lo,h=1.0,float(cur)
                    while h>lo*1.0005:
                        m=(lo*h)**.5
                        if fl(m,k,r,g,t):h=m
                        else:lo=m
                    if best is None or h<best[0]:best=(h,r,g,t)
        if best is None:break
        lo=int(best[0]*1.001)+1
        if lo>=cur:break
        r,g,t=best[1:]; r=round(r,2)
        assert survives(lo,k,r,g,t) and Nmax(k,r,g)>=cur
        used.append((str(lo),str(cur),k,(r,g,t)));cur=lo-1
    if best is None and used and k<used[-1][2]-1:break
print("N0=%.4e"%(cur+1),cur+1,len(used),used[-1]);json.dump(used,open("ranges2.json","w"))
