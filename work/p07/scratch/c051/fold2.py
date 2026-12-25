import sys; sys.path.insert(0,'/home/user/open-math-swarm/work/p07/scratch/c051')
from fold import *
for p in [(1,6),(1,8),(1,10),(3,5),(4,5),(2,7),(3,7),(5,8),(1,13)]:
    N=p[0]**2+p[0]*p[1]+p[1]**2
    r=solve(p,100); print(p,N,r[0],r[1],r[2],"eta %.2f"%(r[1]**2/r[3]),flush=True)
