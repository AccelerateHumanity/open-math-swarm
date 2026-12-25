# Hand-checkable tables for the explicit counterexample (integers only, brute force over trajectories).
from itertools import product
from math import prod
A=[[2048,256,0,1792],[1024,2048,1024,0],[0,256,2048,1792],[7,0,7,4082]]; B=[8,2,8,2048]
wt=lambda x:B[x[0]]*prod(A[a][b] for a,b in zip(x,x[1:]))
q={}
for x in product(range(4),repeat=3):
    if wt(x): q[frozenset(x)]=q.get(frozenset(x),0)+wt(x)
print('q_S * 2066*4096^2'); [print(sorted(S),v) for S,v in sorted(q.items(),key=lambda z:(len(z[0]),sorted(z[0])))]
assert sum(q.values())==2066*4096**2
N2=0
for S in q:
    for T in q:
        if len(S|T)==4: N2+=q[S]*q[T]
print('N2',N2)
cl={}
for x in product(range(4),repeat=5):
    if wt(x) and len(set(x))==4:
        r=tuple({0:2,2:0}.get(v,v) for v in x); k=min(x,x[::-1],r,r[::-1]); cl.setdefault(k,[0,wt(x)]); cl[k][0]+=1; assert cl[k][1]==wt(x)
for k,(m,w) in sorted(cl.items()): print(k,m,w)
N1=sum(m*w for m,w in cl.values()); print('N1',N1,'2066*N1',2066*N1,'N2<',N2<2066*N1, N2/(2066*N1))
