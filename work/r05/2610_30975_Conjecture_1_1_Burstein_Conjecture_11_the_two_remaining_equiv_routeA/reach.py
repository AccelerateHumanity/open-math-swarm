from hank import rank
from trans import *
for step in (stepA,stepB):
    for p in range(0,7):
        vs=[run(step,w) for n in range(p+1) for w in product('MDU',repeat=n)]
        idx=sorted({x for v in vs for x in v},key=str)
        print(p,'states',len(idx),'rank of reached span',rank([[v[x] for x in idx] for v in vs]) if p<6 else '-')
# joint span: rank of (A,B) stacked
for p in range(0,6):
    vs=[]
    for n in range(p+1):
        for w in product('MDU',repeat=n):
            a=run(stepA,w); b=run(stepB,w); vs.append({**{('A',x):m for x,m in a.items()},**{('B',x):m for x,m in b.items()}})
    idx=sorted({x for v in vs for x in v},key=str)
    print(p,'joint',rank([[v.get(x,0) for x in idx] for v in vs]))
