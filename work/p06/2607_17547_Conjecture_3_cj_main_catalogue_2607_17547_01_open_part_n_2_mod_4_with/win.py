import fam,itertools,sys
from trans2 import *
n0=int(sys.argv[1]);L=n0//2
names=[a for a,_ in fam.CFG[n0]]
fam.Z[n0]=int(sys.argv[2])
W=range(0,L,2)
for ws in sorted(itertools.product(W,W,W),key=lambda w:-sum(w)):
    fam.CFG[n0]=list(zip(names,ws));fam.HEAD[n0]=fam.head(n0)
    sp=specials(n0)
    if len({b for a,b in sp})<3 or len({a+b+delta(n0,0,a,b) for a,b in sp})<3: continue
    if not all(check(n0,m) for m in(0,1,5)): continue
    ok=[]
    for miss in range(3):
        g=[]
        for p1 in range(L,L-5,-1):
            for a in (0,1):
                r=solve(n0,0,0,p1,a,miss,5)
                if isinstance(r,list): g.append((p1,a))
        ok.append(g)
        if len([1 for q in ok if not q])>1: break
    if len([1 for q in ok if q])>1: print(ws,ok,flush=True)
