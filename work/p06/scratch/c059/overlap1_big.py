# larger parameters for Conj 10.6 (2611.12829); prints smallest log-ratio of S-fraction coefficients
import sys,time
from overlap1 import seq,sfrac
t=time.time()
for p,q in [(1,1),(1,2),(2,2),(1,5),(4,4),(1,12),(8,8),(3,12)]:
    for g in (3,4,5,7,10,15):
        if time.time()-t>330: raise SystemExit
        R=30 if p+q<9 else 20
        r=sfrac(seq(p,g,q,R)); print(p,g,q,R,"ok" if r is None else r,round(time.time()-t,1),flush=True)
