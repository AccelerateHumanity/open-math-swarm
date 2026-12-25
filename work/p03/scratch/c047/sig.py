B0=[[0,1,-1,-1,0,0],[-1,0,1,0,-1,0],[1,-1,0,0,0,-1],[1,0,0,0,-1,1],[0,1,0,1,0,-1],[0,0,1,-1,1,0]]
import itertools
from collections import deque
def mut(B,k):
    n=len(B)
    return [[-B[i][j] if k in(i,j) else B[i][j]+((B[i][k]>0)-(B[i][k]<0))*max(B[i][k]*B[k][j],0) for j in range(n)] for i in range(n)]
def ext(vs):
    m=len(vs);B=[r[:]+[v[i] for v in vs] for i,r in enumerate(B0)]
    return B+[[-v[i] for i in range(6)]+[0]*m for v in vs]
M=[0,1,2,0,3,4,5,3]
E=[[int(i==j) for i in range(6)] for j in range(6)]
import random
vs=E+[[-x for x in e] for e in E]
B=ext(vs)
sg=lambda v:''.join('+' if x>0 else '-' if x<0 else '0' for x in v)
for t in range(1,8*40+1):
    B=mut(B,M[(t-1)%8])
    if t%8==0 and t in(8,16,24,80,160,320):
        print(t,[sg([B[i][6+j] for i in range(6)]) for j in range(12)], "mutable part = B0:",[r[:6] for r in B[:6]]==B0)
print("e1:",[B[i][6] for i in range(6)])
# search small vectors with persistent zero / different limits
pats={}
for a in itertools.product((-1,0,1),repeat=6):
    B=ext([list(a)])
    s=[]
    for t in range(1,8*12+1):
        B=mut(B,M[(t-1)%8])
        if t%8==0 and t>=8*9: s.append(sg([B[i][6] for i in range(6)]))
    pats.setdefault(tuple(s),[]).append(a)
for s,l in sorted(pats.items(),key=lambda z:-len(z[1])): print(s,len(l),l[:3])
