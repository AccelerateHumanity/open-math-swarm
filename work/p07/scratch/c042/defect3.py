import random, sympy as sp
from defect import check
random.seed(1)
n=5; c=0
for t in range(200000):
    A=[[random.randint(0,1) for _ in range(n)] for _ in range(n)]
    r=check(A)
    if r and any(z[0]==3 for z in r[0]): print(A,r); c+=1
    if c>=2: break
