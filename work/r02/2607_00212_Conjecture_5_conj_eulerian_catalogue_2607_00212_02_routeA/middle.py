# is every label word solvable by a colouring that has a nonzero step at interior visit s0 and does not look at the label at s0 ?
import itertools
from cyc import *
def g3(b,r,s0):
    good=set()
    for c,xw in solve_sets(b,r):
        if any(c[s]==c[s-1] for s in range(1,b)): continue
        part={():xw}; part=[((),xw)]
        for s in range(1,b):
            new=[]
            for l,xp in part:
                for t in ((0,1,2) if s!=s0 else ('*',)):
                    p=(c[s-1],c[s]); x=x4(*p,*[i for i in range(3) if i!=t]) if t!='*' else tuple(0 if i in p else -1 for i in range(3))
                    if ok(c[s-1],xp,x): new.append((l+(t,),x))
            part=new
        for l,x in part:
            if ok(c[-1],x,xw): good.add(l)
    return good
for b in range(5,11):
    for r in range(3):
        if (b+r)%3==0: continue
        res=[]
        for s0 in range(1,b):
            res.append((s0,3**(b-2)-len(g3(b,r,s0))))
        print(b,'r',r,'m',(b+r)%3,res,flush=True)
