import fam,itertools,sys,random
import trans2
from trans2 import *

n0=int(sys.argv[1]);L=n0//2;seed=int(sys.argv[2]);random.seed(seed)
base=[a for a,_ in fam.CFG[n0]]
orders=sorted(set(itertools.permutations(base)))
from joint import joint
import time;t0=time.time()
best=0;cnt=0
def sv(miss,p1):
    r=solve(n0,0,0,p1,0,miss,4);return isinstance(r,list)
while time.time()-t0<float(sys.argv[3]):
    names=random.choice(orders);ws=[random.randrange(0,L) for _ in range(3)]
    fam.CFG[n0]=list(zip(names,ws));fam.HEAD[n0]=fam.head(n0)
    sp=specials(n0)
    if len({b for a,b in sp})<3 or len({a+b+delta(n0,0,a,b) for a,b in sp})<3: continue
    # depth filter
    L0=[(L-a-delta(n0,0,a,b),b) for a,b in sp]
    P=[p for p in range(L,-1,-1) if sum((b-p)%L>=d for d,b in L0)>=2]
    if not P: continue
    if not all(check(n0,m) for m in(0,1,5)): continue
    cnt+=1;ok=[]
    for miss in range(3):
        ok.append([p for p in P if sv(miss,p)])
        if not ok[-1]: break
    if all(ok):
        got=[]
        for ps in itertools.product(*ok):
            r=joint(n0,[(p,a) for p,a in zip(ps,(0,1,0))],20)
            if isinstance(r,list): got.append(ps)
        print(names,ws,ok,got,flush=True)
print('tested',cnt)
