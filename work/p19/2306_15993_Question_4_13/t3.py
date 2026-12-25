from lib import *
import sys,time
random.seed(int(sys.argv[1])); t0=time.time(); from collections import Counter
sz=Counter(); best={}
while time.time()-t0<float(sys.argv[2]):
    D=random_pp(6); m=missing(D,6)
    if not m: continue
    sz[len(D),len(m)]+=1
    for x,b in m:
        for a in (x,b):
            N=min(len(v) for v in cells(D,a).values()); e=len(a_edges(D,a))
            key=(N,e,len(D))
            if N<=1 and key not in best: best[key]=1; print(key,(x,b),a,sorted(D),flush=True)
            best[key]=best.get(key,0)+1
print(sorted(sz.items())); print(sorted(best.items())[:10])
