# switching conjecture on trees n<=N; signature conjecture on all connected graphs n<=7 (incl K4-e)
import networkx as nx, numpy as np, itertools, random, sys
from networkx.generators.atlas import graph_atlas_g
def eigspaces(A):
    w,V=np.linalg.eigh(A); groups=[]; i=0
    while i<len(w):
        j=i
        while j+1<len(w) and abs(w[j+1]-w[i])<1e-7: j+=1
        groups.append(V[:,i:j+1]); i=j+1
    return groups
def ok(groups,s): return all(np.linalg.norm(P.T@s)>1e-7 for P in groups)
def switch_exists(A,tries=200):
    n=len(A); g=eigspaces(A)
    for _ in range(tries):
        s=np.random.choice([-1.,1.],n)
        if ok(g,s): return True
    for bits in itertools.product([-1.,1.],repeat=n-1):
        if ok(g,np.array((1.,)+bits)): return True
    return False
N=int(sys.argv[1]) if len(sys.argv)>1 else 16
for n in range(3,N+1):
    bad=0;cnt=0
    for T in nx.nonisomorphic_trees(n):
        cnt+=1
        if not switch_exists(nx.to_numpy_array(T)): bad+=1; print("TREE FAIL",n,list(T.edges()),flush=True)
    print("trees",n,cnt,bad,flush=True)
# signature conjecture for all connected graphs <=7
for G in graph_atlas_g():
    n=len(G)
    if n<3 or not nx.is_connected(G): continue
    E=list(G.edges()); found=False
    sigs=list(itertools.product([1,-1],repeat=len(E))); random.shuffle(sigs)
    one=np.ones(n)
    for sg in sigs:
        A=np.zeros((n,n))
        for (u,v),x in zip(E,sg): A[u,v]=A[v,u]=x
        if ok(eigspaces(A),one): found=True;break
    if not found: print("SIGNATURE FAIL",n,E,flush=True)
print("sig done")
