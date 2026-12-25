import itertools, sympy as sp, networkx as nx
x=sp.symbols('x')
from defect import check
import sys
n=int(sys.argv[1]); maxe=int(sys.argv[2]); want=int(sys.argv[3])
cnt=0
for ent in itertools.product(range(maxe+1),repeat=n*n):
    A=[list(ent[i*n:(i+1)*n]) for i in range(n)]
    if any(A[i][i] for i in range(n)) and want==3: pass
    r=check(A)
    if r and any(t[0]==want for t in r[0]):
        print(A,r); cnt+=1
        if cnt>3: break
