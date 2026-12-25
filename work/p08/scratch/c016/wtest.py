from drinfeld import *
from minor import detp
import sys
for (p,rr) in [(3,1),(5,1),(7,1),(3,2),(11,1),(13,1),(5,2),(3,3)]:
    q=p**rr; fails=[]; cnt=0
    for j in range(q-1):
        for n in range(1,int(sys.argv[1]),2):
            T=Tmat(q,p,j,n); r=rank_p(T,p)
            if r==0: continue
            c=(n+1)//2; cnt+=1
            M=[[T[a][b]*(-1)**((b+1-c)%2) % p for b in range(n)] for a in range(n)]
            for a in range(n): M[a][a]=(M[a][a]-1)%p
            if detp(M,p)==0: fails.append((j,n,r))
    print(q,cnt,len(fails),fails[:15],flush=True)
