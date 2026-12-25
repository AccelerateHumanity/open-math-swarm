import sys
from cut2 import *
n=int(sys.argv[1]); lo,hi,st=map(int,sys.argv[2:5])
n0=head(n)[3]
for R in range(lo,hi,st):
    sq2.RR[n%4]=R
    assert latin(square(n))
    for i in range(3):
        good=[];to=0;tested=0
        for C1 in range(n):
          for C2 in range(C1,n):
            for var in(0,1):
              T=solve(n,i,cut=(R,C1,C2,var),tl=5)
              if T is not None: tested+=1
              if isinstance(T,list): good.append((C1,C2,var))
              elif T=='TO':to+=1
        print(n,R,i,len(good),good[:8],'tested',tested,'TO',to,flush=True)
        if not good: break
