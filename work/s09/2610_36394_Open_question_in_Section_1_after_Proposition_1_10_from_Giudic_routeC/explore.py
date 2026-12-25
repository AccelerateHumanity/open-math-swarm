# T = AGL(1,9) (order 72) on the 12 lines of AG(2,3); A = V^k, B = pairs{i<j} x T ; w ~ (i,j,pi) iff pi(w_i)=w_j
import itertools,sys
from pynauty import Graph,autgrp
from sympy.combinatorics import Permutation,PermutationGroup
def mul(a,b): return ((a[0]*b[0]-a[1]*b[1])%3,(a[0]*b[1]+a[1]*b[0])%3)  # F9=F3[i]
F=[(a,b) for a in range(3) for b in range(3)]
add=lambda a,b:((a[0]+b[0])%3,(a[1]+b[1])%3)
lines=sorted({tuple(sorted(add(p,mul((c,0),d)) for c in range(3))) for p in F for d in F if d!=(0,0)})
ix={l:i for i,l in enumerate(lines)}
def act(f): return tuple(ix[tuple(sorted(f(p) for p in l))] for l in lines)
U=[u for u in F if u!=(0,0)]
T=sorted({act(lambda p:add(mul(u,p),v)) for u in U for v in F})
assert len(lines)==12 and len(T)==72
def run(T,m,k):
    A=list(itertools.product(range(m),repeat=k)); n=len(A)
    B=[(i,j,t) for i in range(k) for j in range(i+1,k) for t in T]
    adj={a:[n+b for b,(i,j,t) in enumerate(B) if t[w[i]]==w[j]] for a,w in enumerate(A)}
    g=Graph(n+len(B),adjacency_dict=adj,vertex_coloring=[set(range(n)),set(range(n,n+len(B)))])
    gens,m1,m2,orb,no=autgrp(g)
    print("k",k,"|A|",n,"|B|",len(B),"|Aut|",m1*10**m2,"orbits",no,flush=True)
    return gens,n
if __name__=="__main__":
    for k in (2,3): run(T,12,k)
