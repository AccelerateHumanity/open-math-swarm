# exact (rational) check that a printed partition of a configuration file has a common point
import re,sys,subprocess
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
r=int(sys.argv[1])
def det(a,b,c,d):
    u,v,w=[[p[i]-a[i] for i in range(3)] for p in(b,c,d)]
    return u[0]*(v[1]*w[2]-v[2]*w[1])-u[1]*(v[0]*w[2]-v[2]*w[0])+u[2]*(v[0]*w[1]-v[1]*w[0])
for line in open(sys.argv[2]):
    if not line.startswith('('):continue
    C=[tuple(map(float,m.split(','))) for m in re.findall(r'\(([^)]*)\)',line)];assert len(C)==4*r
    out=subprocess.run(['./show',str(r)],input=' '.join(repr(x) for p in C for x in p),text=True,capture_output=True).stdout.split('\n')
    ok=0
    for l in filter(None,out):
        q=list(map(int,l.split()));assert all(sorted(q[k*r:k*r+r])==list(range(r)) for k in range(4))
        T=[[C[k*r+q[k*r+j]] for k in range(4)] for j in range(r)]
        A=[];B=[]
        for t in T:
            M=np.linalg.inv(np.array([list(p)+[1] for p in t]).T)
            for row in M: n=np.linalg.norm(row[:3]);A.append(list(-row[:3]/n)+[1]);B.append(row[3]/n)
        z=linprog([0,0,0,-1],A_ub=A,b_ub=B,bounds=[(None,None)]*3+[(None,1)]);x=[F(float(v)) for v in z.x[:3]]
        good=all(det(*[x if i==k else [F(v) for v in p] for i,p in enumerate(t)])*det(*[[F(v) for v in p] for p in t])>0 for t in T for k in range(4))
        ok+=good
    print('exactly verified partitions:',ok,'of',len(list(filter(None,out))),'depth',z.x[3])
