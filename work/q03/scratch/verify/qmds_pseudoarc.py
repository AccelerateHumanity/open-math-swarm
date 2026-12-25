# Check: for random F_3-subspace C (dim 12) of (F_9 x F_9)^n, the statement
# "every nonzero x in C^perp (trace-symplectic) has weight>=4" <=> "column spaces of any 3 blocks span F_3^12".
import random, itertools
import numpy as np
p=3
# F_9 = F_3[i]/(i^2+1); element a+b i as vector (a,b). trace(a+bi)=2a.
def mul(x,y): a,b=x; c,d=y; return ((a*c-b*d)%p,(a*d+b*c)%p)
def tr(x): return (2*x[0])%p
basis=[(1,0),(0,1)]
# per-site F_3 coordinates: (u, v) in F_9^2 -> 4 F_3 coords. form B(x,y)=tr(x2*y1 - x1*y2)
def site_vec(c): return ((c[0],c[1]),(c[2],c[3]))
J=np.zeros((4,4),dtype=int)
for i in range(4):
  for j in range(4):
    e=[0]*4; e[i]=1; f=[0]*4; f[j]=1
    x=site_vec(e); y=site_vec(f)
    s=mul(x[1],y[0]); t=mul(x[0],y[1])
    J[i,j]=tr(((s[0]-t[0])%p,(s[1]-t[1])%p))
def rank(M):
  M=M.copy()%p; r=0; rows,cols=M.shape
  for c in range(cols):
    piv=None
    for i in range(r,rows):
      if M[i,c]%p: piv=i;break
    if piv is None: continue
    M[[r,piv]]=M[[piv,r]]; M[r]=(M[r]*pow(int(M[r,c]),p-2,p))%p
    for i in range(rows):
      if i!=r and M[i,c]: M[i]=(M[i]-M[i,c]*M[r])%p
    r+=1
  return r
def nullspace(A):
  # returns basis of {x: A x = 0}
  rows,cols=A.shape; M=A.copy()%p; piv=[]; r=0
  for c in range(cols):
    pr=None
    for i in range(r,rows):
      if M[i,c]: pr=i;break
    if pr is None: continue
    M[[r,pr]]=M[[pr,r]]; M[r]=(M[r]*pow(int(M[r,c]),p-2,p))%p
    for i in range(rows):
      if i!=r and M[i,c]: M[i]=(M[i]-M[i,c]*M[r])%p
    piv.append(c); r+=1
  free=[c for c in range(cols) if c not in piv]; B=[]
  for f in free:
    v=np.zeros(cols,dtype=int); v[f]=1
    for i,c in enumerate(piv): v[c]=(-M[i,f])%p
    B.append(v)
  return np.array(B)
random.seed(1); n=5; agree=0; pos=0
for trial in range(300):
  G=np.random.randint(0,3,(12,4*n))
  if rank(G)<12: continue
  # x in C^perp iff G * blockdiag(J) x = 0  (B(x,y)= x^T J y ; need y^T J^T x)
  BJ=np.kron(np.eye(n,dtype=int),J.T)
  N=nullspace((G@BJ)%p)
  ws=[]
  minw=99
  for coeffs in itertools.product(range(3),repeat=len(N)):
    if not any(coeffs): continue
    x=(np.array(coeffs)@N)%p
    w=sum(1 for i in range(n) if x[4*i:4*i+4].any()); minw=min(minw,w)
  cond=all(rank(np.hstack([G[:,4*i:4*i+4] for i in T]))==12 for T in itertools.combinations(range(n),3))
  agree += ((minw>=4)==cond); pos+=cond
  if (minw>=4)!=cond: print("MISMATCH",minw,cond)
print("trials agree",agree,"cond true",pos, "Jdet", round(np.linalg.det(J))%3)
