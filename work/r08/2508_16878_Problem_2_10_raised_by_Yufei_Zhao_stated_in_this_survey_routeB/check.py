# Exact check on small graphs: 0 <= E mc(G[S]) - mc(G)/4 <= (3/16) sqrt(2 m n), S uniform subset;
# and the hub example: density of G versus density of G minus its hubs.
import random, math
def mc_all(n,E):
    N=1<<n; ins=[0]*N; adj=[0]*n
    for a,b in E: adj[a]|=1<<b; adj[b]|=1<<a
    for S in range(1,N):
        v=S.bit_length()-1; R=S^(1<<v); ins[S]=ins[R]+bin(adj[v]&R).count('1')
    mc=[0]*N
    for S in range(1,N):
        A=S
        while A:
            c=ins[S]-ins[A]-ins[S^A]
            if c>mc[S]: mc[S]=c
            A=(A-1)&S
    return mc
random.seed(1); worst=0; tests=0
for n in range(3,10):
    for t in range(25):
        p=1.0 if t==0 else random.random()
        E=[(i,j) for i in range(n) for j in range(i) if random.random()<=p]
        if not E: continue
        mc=mc_all(n,E); gap=sum(mc)/2**n-mc[-1]/4
        r=gap/(3/16*math.sqrt(2*len(E)*n)); assert -1e-9<=gap and r<=1; worst=max(worst,r); tests+=1
print("graphs",tests,"max gap/bound",round(worst,4))
for K in (1,2,4,10,50):  # K hubs joined to t disjoint K_{2K}, hubs independent; per-clique densities
    full=max((K-a)*(2*K-b)+a*b+b*(2*K-b) for a in (0,K) for b in range(2*K+1))
    # hub split a on side A, all cliques optimised: concave in b, so check every a too
    full=max(max(a*(2*K-b)+(K-a)*b+b*(2*K-b) for b in range(2*K+1)) for a in range(K+1))
    print("K",K,"mc/e of G",full/(2*K*K+K*(2*K-1)),"mc/e of G minus hubs",K*K/(K*(2*K-1)))
