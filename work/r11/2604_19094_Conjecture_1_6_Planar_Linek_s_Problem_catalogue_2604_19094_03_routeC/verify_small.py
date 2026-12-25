# Independent check: for n = 1..N build the explicit graph from the continued-fraction
# certificate, and verify by brute force that it is connected, planar and has exactly n independent sets.
import networkx as nx, sys
from functools import lru_cache
N=int(sys.argv[1]) if len(sys.argv)>1 else 400
fib=[2,3]
while fib[-1]<10**6: fib.append(fib[-1]+fib[-2])
def fact(k):  # list of path lengths m (i(P_m)=F_{m+2}) with product k, or None
    if k==1: return []
    for j,f in enumerate(fib):
        if f>k: break
        if k%f==0:
            r=fact(k//f)
            if r is not None: return [j+1]+r   # fib[j]=F_{j+3}=i(P_{j+1})
    return None
def cert(n):
    c=round(n*0.381966)
    for t in range(0,n):
        for x in (c-t,c+t):
            if x<1 or 2*x>n: continue
            a,b=x,n-x; ks=[]; ok=True
            while not(a==1 and b==1):
                if a>=b: ok=False;break
                k=(b-1)//a
                if fact(k) is None: ok=False;break
                ks.append(k); a,b=b-k*a,a
            if ok: return ks[::-1]
    return None
def build(ks):
    G=nx.Graph(); G.add_node(0); v=0; nxt=1
    for k in ks:
        t=nxt; nxt+=1; G.add_edge(v,t)
        for m in fact(k):
            path=list(range(nxt,nxt+m)); nxt+=m
            for u in path: G.add_edge(v,u); G.add_edge(t,u)
            for u,w in zip(path,path[1:]): G.add_edge(u,w)
        v=t
    return G
def count(G):
    nodes=list(G.nodes()); idx={u:i for i,u in enumerate(nodes)}
    nb=[0]*len(nodes)
    for u,w in G.edges(): nb[idx[u]]|=1<<idx[w]; nb[idx[w]]|=1<<idx[u]
    @lru_cache(None)
    def f(mask):
        if mask==0: return 1
        i=(mask&-mask).bit_length()-1
        return f(mask&~(1<<i)) + f(mask&~(1<<i)&~nb[i])
    return f((1<<len(nodes))-1)
bad=0
for n in range(2,N+1):
    ks=cert(n)
    if ks is None: print("no cert",n); bad+=1; continue
    G=build(ks)
    ok=nx.is_connected(G) and nx.check_planarity(G)[0] and count(G)==n
    if not ok: print("BAD",n,ks); bad+=1
print("checked 2..",N,"bad",bad,"(n=1: empty graph)")
