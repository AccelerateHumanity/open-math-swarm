import math,subprocess
from known import run,pent
Z=(0,0)
print('F+F',run(4,[p+Z for p in pent]+[Z+p for p in pent]),flush=True)
print('FxF',run(4,[p+q for p in pent for q in pent]),flush=True)
print('F+sq',run(4,[p+Z for p in pent]+[Z+p for p in [(1,0),(-1,0),(0,1),(0,-1)]]),flush=True)
C=lambda n,k:[tuple(f(2*math.pi*j*i/n) for j in range(1,k+1) for f in (math.cos,math.sin)) for i in range(n)]
for n in (6,7,8,9,11): print('cyclic',n,run(4,C(n,2)),flush=True)
