"""Sanity test of the dichotomy on finite circular analogues.
Take a random rotation-invariant ternary relation R on Z/N that is a union of
'types with boundary m': the type of (x,y,z) records the differences that are <= m
in absolute value and the cyclic orientation.  Prediction (N large against m):
 - if R depends on orientation at far triples, Aut(R) is inside the dihedral group
   (R defines |x-y|=1), so |Aut| divides 2N;
 - this is tested by computing Aut(R) with igraph (BLISS).
Binary relations 'near-type only' are included as local controls."""
import random, sys
import igraph
def typ(x,y,z,N,m):
    def d(a,b):
        t=(b-a)%N
        if t>N//2: t-=N
        return t if abs(t)<=m else None
    if len({x,y,z})<3: o=0
    else: o=1 if (y-x)%N<(z-x)%N else -1
    return (d(x,y),d(y,z),d(x,z),o)
def aut(N,R):
    # vertices: N points, 3 copies of the points (coordinate positions), one vertex per triple
    T=list(R); n=4*N+len(T)
    edges=[(p,N*(c+1)+p) for p in range(N) for c in range(3)]
    for i,(x,y,z) in enumerate(T): edges+=[(4*N+i,N+x),(4*N+i,2*N+y),(4*N+i,3*N+z)]
    col=[0]*N+[1]*N+[2]*N+[3]*N+[4]*len(T)
    g=igraph.Graph(n=n,edges=edges)
    return [x[:N] for x in g.automorphism_group(color=col)], g.count_automorphisms(color=col)
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
stats={}
for trial in range(int(sys.argv[2]) if len(sys.argv)>2 else 300):
    m=random.choice([1,2]); N=random.choice([17,18,19,20])
    types={}
    for x in range(N):
        for y in range(N):
            for z in range(N): types.setdefault(typ(x,y,z,N,m),[]).append((x,y,z))
    p=random.choice([.1,.3,.5]); ch={t for t in types if random.random()<p}
    # force dependence on orientation for far triples
    ch.discard((None,None,None,-1)); ch.add((None,None,None,1))
    if random.random()<.5:   # sparse: only the far type plus at most two more types
        ch={(None,None,None,1)}|set(random.sample(sorted(types,key=str),random.randint(0,2)))-{(None,None,None,-1)}
    R=[t for c in ch for t in types[c]]
    gens,size=aut(N,R)
    good=all((g[(i+1)%N]-g[i])%N in (1,N-1) for g in gens for i in range(N))
    stats[good]=stats.get(good,0)+1
    if not good: print("NOT neighbour-preserving",N,m,size,sorted(ch,key=str)[:6])
print("orientation-dependent relations: neighbour-preserving?",stats)
# control: local relation x-y=2 (blocks mod 2 may move independently)
N=20; print("control |Aut(x-y=2)| on Z/20:",aut(N,[(x,(x+2)%N,x) for x in range(N)])[1],"(expected 200)")
