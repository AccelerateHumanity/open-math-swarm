# Calibration: LP (4), as formalised, on the paper's Figure 6 graph (edge list read off the printed
# assignment on p.29, not off the drawing). The paper reports r(G)=12 and LP value 12.5. Floating-point HiGHS.
import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint
E=[(1,2),(6,7),(11,12),(13,14),(2,3),(7,8),(3,4),(8,9),(1,6),(4,5),(9,10),(7,12),(5,6),(10,11),(4,13),(10,13)]
A=[];b=[]
for m in range(1<<14):
    k=bin(m).count('1')
    if k<2: continue
    r=[(m>>(u-1))&(m>>(v-1))&1 for u,v in E]
    if sum(r)>k-1: A.append(r);b.append(k-1)
for u,v in E: A.append([int(e==(u,v)) for e in E]);b.append(1)   # |U|=2 constraints
for v in range(1,15): A.append([int(v in e) for e in E]);b.append(2)
A=np.array(A);c=-np.ones(16)
print('rational',-linprog(c,A_ub=A,b_ub=b).fun,'integer',-milp(c,constraints=LinearConstraint(A,ub=b),integrality=np.ones(16)).fun)
