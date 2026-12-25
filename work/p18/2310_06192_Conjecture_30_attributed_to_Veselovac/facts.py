# usage: facts.py OUT m dlo dhi lmax time_limit : search clear(m, d, chain l) and store block-level solutions as JSON lines
import sys,time,json,random
from bp import *
out,m,lo,hi,lmax,tl=sys.argv[1],*map(int,sys.argv[2:7])
if m>=5:
    for c in range(6): setP(4,c,range(c+1,10))
    C[(4,0)].discard(10)
if m>=6:
    for c in range(6): setP(5,c,range(c+1,15 if c<4 else 12))
random.seed(1)
for d in range(lo,hi):
    for l in range(0,min(d,lmax+1)):
        t=time.time();x=auto(m,l,d,tl=tl,tries=4)
        print(m,d,l,bool(x),round(time.time()-t),flush=True)
        if x: open(out,'a').write(json.dumps([m,d,l,x])+'\n')
