# Independent exact check of LP (4) of arXiv:2304.13299 for the graph in solution.lean.
# Edges are parsed from the Lean matrix w (not from the write-up); LP is built from the paper's text.
import re, os
from fractions import Fraction as F
from itertools import combinations
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','solution.lean')).read()
body=src[src.index('def w :'):src.index('theorem w_symm')]
W=[[int(t) for t in r.split(',')] for r in re.findall(r'\[(\d(?:, \d)+)\]',body)]
n=len(W); assert n==9 and all(len(r)==9 for r in W)
assert all(W[a][b]==W[b][a] for a in range(n) for b in range(n)) and all(W[a][a]==0 for a in range(n))
E=[(a,b) for a in range(n) for b in range(a+1,n) if W[a][b]]
print(len(E),'edges',E)
rows=[]
for k in range(2,n+1):
    for U in combinations(range(n),k):
        rows.append((('U',U),[int(a in U and b in U) for a,b in E],k-1))
for v in range(n): rows.append((('v',v),[int(v in e) for e in E],2))
x=[F(W[a][b],3) for a,b in E]
assert all(sum(c*t for c,t in zip(r,x))<=b for _,r,b in rows)
print(len(rows),'constraints hold; primal value',sum(x))
y={('U',(0,4)):F(1,3),('U',(2,6)):F(1,3),('U',(3,8)):F(1,3),('U',(0,2,4,6,7)):F(1,3),('U',(1,5)):F(2,3),
   ('v',0):F(1,3),('v',1):F(1,3),('v',6):F(1,3),('v',7):F(2,3),('v',8):F(2,3)}
R={k:(r,b) for k,r,b in rows}
assert all(sum(c*R[k][0][i] for k,c in y.items())>=1 for i in range(len(E)))
print('dual feasible; dual value',sum(c*R[k][1] for k,c in y.items()))
