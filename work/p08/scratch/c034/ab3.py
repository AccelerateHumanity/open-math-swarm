# finish check: where a+c>2, D''(0)>0 and D>=0 at t=5,5.25 (so a<=A possible), are all D^(n)(0)>=0?
import numpy as np, math
from ab2 import v
pts=0;mn=9;mg=9;cm=0
for c in np.linspace(0,.6,121):
    for a in np.linspace(2-c,7/3,120):
        if a+c<=2: continue
        d=v(a,c,90)
        if d[2]<=0: continue
        if min(sum(d[n]*t**n/math.factorial(n) for n in range(90)) for t in (4.5,5.,5.25,5.5))<0: continue
        pts+=1; cm=max(cm,c); mn=min(mn,d[3]); mg=min(mg,d[3]-(1-(1-c)/a)*d[2])
        if min(d[2:60])<0: print("fail",a,c)
print("points",pts,"max c",cm,"min D'''(0)",mn,"min g",mg)
