import random, sys
from ceq import *
random.seed(int(sys.argv[1])); M=int(sys.argv[2])
seen={}
for t in range(int(sys.argv[3])):
    k=random.randint(1,4)
    gens=[(random.randint(0,4),random.randint(0,4)) for _ in range(k)]
    gens=[g for g in gens if g!=(0,0)]
    if not gens: continue
    inI,inII=make(gens)
    atoms=[(x,y) for x in range(M+1) for y in range(M+1) if inI((x,y)) and not inII((x,y))]
    best=0;arg=None
    for s in range(2,M+1):
      for x in range(s+1):
        a=(x,s-x)
        if not inI(a): continue
        c,n=ceq(a,atoms)
        if n>4000: continue
        if c>best: best,arg=c,a
    if best>=3: print(sorted(set(gens)),best,arg,flush=True)
