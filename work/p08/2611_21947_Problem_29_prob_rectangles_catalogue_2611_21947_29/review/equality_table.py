"""The 25 candidate directions (up to sign) for equality in W*G >= 2|v|^2, exact integers.
Vertices B,C,D,A; g_j=q_j.v; p_j=v.V_j. Equality iff every j with g_j>0 has p_j=max, every g_j<0 has p_j=min."""
from math import gcd
V=dict(B=(2,2,1),C=(0,-1,-1),D=(1,0,0),A=(0,0,0)); q=dict(B=(0,1,-1),C=(0,1,-2),D=(1,-2,2),A=(-1,0,1))
dot=lambda a,b:sum(x*y for x,y in zip(a,b)); sub=lambda a,b:tuple(x-y for x,y in zip(a,b))
def cr(a,b):
    c=(a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]); g=gcd(*c); return tuple(x//g for x in c)
N='ABCD'; n=ok=0
def show(kind,v):
    global n,ok; n+=1
    if [dot(q[k],v) for k in N if dot(q[k],v)][0]<0: v=tuple(-x for x in v)
    g={k:dot(q[k],v) for k in N}; p={k:dot(v,V[k]) for k in N}; M,m=max(p.values()),min(p.values())
    e=all((g[k]<=0 or p[k]==M) and (g[k]>=0 or p[k]==m) for k in N); ok+=e
    assert e==((M-m)*sum(map(abs,g.values()))==2*dot(v,v))
    print(f"{kind:22s} v={v!s:14s} g(ABCD)={[g[k] for k in N]} p(ABCD)={[p[k] for k in N]}",(M-m)*sum(map(abs,g.values())),2*dot(v,v),"EQUALITY" if e else "")
from itertools import combinations
for i,j in combinations(N,2): show("edge "+i+j,cr(*[q[k] for k in N if k not in (i,j)]))
for l in N:
    for i in N:
        if i!=l:
            j,k=[x for x in N if x not in (i,l)]; show(f"altitude {i} to {j}{k}",cr(q[l],sub(V[j],V[k])))
for i in N: show("normal opposite "+i,q[i])
for j in 'BCD': k,l=[x for x in 'BCD' if x!=j]; show(f"perp A{j},{k}{l}",cr(V[j],sub(V[k],V[l])))
print(n,ok)
