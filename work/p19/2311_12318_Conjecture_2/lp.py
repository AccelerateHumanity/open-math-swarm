import itertools, sys
from scipy.optimize import linprog
import numpy as np
def cubes(d,N):
    cs=set()
    for S in itertools.combinations_with_replacement(range(N),d):
        sums={0}
        for a in S: sums|={(s+a)%N for s in sums}
        # nonempty subset sums: recompute properly
        ss=set(); cur={0:True}
        part=[0]
        for a in S:
            part=part+[(p+a)%N for p in part]
        cs.add(frozenset(part[1:]))
    # keep minimal
    cs=sorted(cs,key=len); mins=[]
    for c in cs:
        if not any(m<=c for m in mins): mins.append(c)
    return mins
for d,N in [(int(a.split(',')[0]),int(a.split(',')[1])) for a in sys.argv[1:]]:
    cs=cubes(d,N)
    A=np.zeros((len(cs),N)); 
    for i,c in enumerate(cs):
        for z in c: A[i,z]=1
    b=np.array([len(c)-1 for c in cs])
    # LP: max sum x, x in [0,1], sum_{z in c} x_z <= |c|-1
    r=linprog(-np.ones(N),A_ub=A,b_ub=b,bounds=[(0,1)]*N,method='highs')
    print(d,N,len(cs),-r.fun,(d-1)*N/d)
