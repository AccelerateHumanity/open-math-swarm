import sys
from cut2 import *
for n in map(int,sys.argv[1:]):
    sq2.RR[n%4]=head(n)[3]
    assert latin(square(n)) and latin(square(n+4)) and latin(square(n+8))
    for i in range(3):
        good=[];to=0;tested=0
        for C1 in range(n):
          for C2 in range(C1,n):
            for var in(0,1):
              T=solve(n,i,cut=(n,C1,C2,var),tl=5)
              if T is not None: tested+=1
              if isinstance(T,list): good.append((C1,C2,var))
              elif T=='TO':to+=1
        print(n,i,len(good),good,'tested',tested,'TO',to,flush=True)
