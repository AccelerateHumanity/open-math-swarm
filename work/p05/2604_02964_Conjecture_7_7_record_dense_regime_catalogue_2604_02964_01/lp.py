# LP for a Lyapunov certificate G(p,q,r) (unnormalised) with TG <= phi^4 G - max(0,r+p+q-1) + C, G >= 0
import numpy as np
from scipy.optimize import linprog
f=(1+5**.5)/2; h=(1,f); mu=f**4
T={0:[(0,0),(0,1)],1:[(1,0),(1,1),(0,1)]}  # (committed chi, new pending)
# vars: a, b00,b01,b11, c00,c01,c11, C ; G = a h h r(r+1) + b r + c
def ix(p,q): return p+q
def row(p,q,r):
    v=np.zeros(8); v[0]=h[p]*h[q]*r*(r+1); v[1+ix(p,q)]=r; v[4+ix(p,q)]=1; return v
A=[];B=[]
for p,q in((0,0),(0,1),(1,1)):
    for r in range(0,12):
        s=-mu*row(p,q,r)
        for c,p2 in T[p]:
            for d,q2 in T[q]: s=s+row(p2,q2,max(0,r+c+d-1))
        s[7]=-1;A.append(s);B.append(-max(0,r+p+q-1))
        g=-row(p,q,r); A.append(g);B.append(0)
r=linprog([0]*7+[1],A_ub=A,b_ub=B,bounds=[(None,None)]*8)
print(r.status,r.x)
