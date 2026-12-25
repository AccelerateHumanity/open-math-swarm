from cut2 import *
import sys
n=int(sys.argv[1]);R=int(sys.argv[2]); sq2.RR[n%4]=R
from collections import Counter
fail=Counter(); best=None
for C1 in range(n):
  for C2 in range(C1,n):
    for var in (0,1):
      ab,ff=(C1,C2) if var==0 else (C2,C1)
      if ff%2: continue
      a=(R+ab)%n; f=(R+ff)%n; S1,S2=min(a,f),max(a,f)
      if S1==S2: continue
      ok=True
      for m in(1,2):
        E=ins(n,R,C1,C2,var,[],m); N=n+4*m
        s=sorted((r+c+delta(N,r,c))%N for r,c in E)
        if s!=sorted(list(range(S1,S1+2*m))+list(range(S2+2*m,S2+4*m))): ok=False
      if not ok: continue
      P=cands(n,0,()); bad=[]
      for r in P:
        q=[]
        for c in P[r]:
          s=(r+c+delta(n,r,c))%n
          N=n+4; (r2,c2),=ins(n,R,C1,C2,var,[(r,c)],1)[:1]
          if (r2+c2+delta(N,r2,c2))%N==s+2*(s>=S1)+2*(s>=S2) and delta(N,r2,c2)==delta(n,r,c): q.append(c)
        if not q: bad.append(r)
        P[r]=q
      for b in bad: fail[b]+=1
      if best is None or len(bad)<best[0]: best=(len(bad),C1,C2,var,bad,{r:P[r] for r in P})
      fail['tot']+=1
print(fail); print(best)
