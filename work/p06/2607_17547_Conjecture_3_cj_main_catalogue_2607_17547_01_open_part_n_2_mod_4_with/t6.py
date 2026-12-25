from trans2 import *
import numpy as np
from scipy.optimize import linprog
for n0,m0,p1 in((28,0,12),(28,0,8),(30,0,12),(28,1,12),(28,2,12)):
    al=cells(n0,m0,0,p1,0);N=n0+4*m0
    K=[(r,c,s) for (r,c),(d,s) in al.items()]
    A=np.zeros((3*N,len(K)))
    for j,q in enumerate(K):
        for k in range(3): A[k*N+q[k],j]=1
    # phase 1
    r=linprog(-np.ones(len(K)),A_ub=A,b_ub=np.ones(3*N))
    print(n0,m0,p1,r.fun)
    y=-r.ineqlin.marginals
    for k in range(3): print('rcs'[k],np.round(y[k*N:(k+1)*N],3).tolist())
