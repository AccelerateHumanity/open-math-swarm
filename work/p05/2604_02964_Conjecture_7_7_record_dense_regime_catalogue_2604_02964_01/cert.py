# maximise slack of the certificate at C=5/2, then round to small denominators
import numpy as np, itertools
from fractions import Fraction as F
from scipy.optimize import linprog
f=(1+5**.5)/2; h=(1,f); mu=f**4; C=2.5
T={0:[(0,0),(0,1)],1:[(1,0),(1,1),(0,1)]}
def row(p,q,r):
    v=np.zeros(7); v[0]=h[p]*h[q]*r*(r+1); v[1+p+q]=r; v[4+p+q]=1; return v
A=[];B=[]
for p,q in((0,0),(0,1),(1,1)):
    R=[]
    for r in range(4):
        s=mu*row(p,q,r)
        for x,p2 in T[p]:
            for y,q2 in T[q]: s=s-row(p2,q2,max(0,r+x+y-1))
        R.append((s,C-max(0,r+p+q-1)))
    A+=[R[0][0],R[1][0],R[2][0]-R[1][0]]; B+=[R[0][1],R[1][1],R[2][1]-R[1][1]]
    for r in range(9): A.append(row(p,q,r));B.append(0)
A=np.array(A);B=np.array(B)   # want A x + B >= 0
sol=linprog([0]*7+[-1],A_ub=np.hstack([-A,np.ones((len(A),1))]),b_ub=B,bounds=[(None,None)]*8)
print(sol.x)
for D in range(1,9):
    base=np.floor(sol.x[:7]*D)
    ok=[]
    for e in itertools.product((-1,0,1,2),repeat=7):
        x=(base+np.array(e))/D; m=(A@x+B).min()
        if m>=0.02: ok.append((m,x))
    if ok:
        m,x=max(ok,key=lambda t:t[0]); print(D,len(ok),m,[str(F(z).limit_denominator(50)) for z in x]); print(np.round(A@x+B,3))
        break
