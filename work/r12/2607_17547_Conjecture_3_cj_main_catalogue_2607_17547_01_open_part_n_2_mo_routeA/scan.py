import sys,itertools
from cut import *
for n in map(int,sys.argv[1:]):
    _,R0,j=params(n)
    for R in sorted({R0,R0+4*j}):
      for i in range(3):
        good=[];to=0
        for C1 in range(0,n):
          for C2 in range(C1,n):
            for var in(0,1):
                T=solve(n,i,cut=(R,C1,C2,var),tl=10)
                if isinstance(T,list): good.append((C1,C2,var))
                elif T=='TO':to+=1
        print(n,R,i,len(good),good[:60],'TO',to,flush=True)
