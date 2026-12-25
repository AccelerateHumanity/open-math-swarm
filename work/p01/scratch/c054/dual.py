# (1) duality: G=complement(F) on n vertices is generically d-rigid iff {x_u.x_v : uv in F} independent in Sym^2(K^r), r=n-1-d
# (2) all unions of cycles C3,C4,... (2-regular F), n<=nmax: Maxwell sharp?   (3) Theorem: Delta<=r/4, |F|<=r(r+1)/2 -> independent
import numpy as np, networkx as nx, random, sys
from rig import rank, rigid, P
def indep(F,r):
    n=F.number_of_nodes(); E=list(F.edges())
    if not E: return True
    if len(E)>r*(r+1)//2: return False
    x=np.random.randint(0,P,(n,r),dtype=np.int64); I,J=np.triu_indices(r)
    U=np.array([e[0] for e in E]);V=np.array([e[1] for e in E])
    M=(x[U][:,I]*x[V][:,J]%P+np.where(I!=J,1,0)*(x[U][:,J]*x[V][:,I]%P))%P
    return rank(M)==len(E)
random.seed(3); bad=0;c=0;s=0
for it in range(600):
    n=random.randint(4,11); F=nx.gnp_random_graph(n,random.random()*.7); G=nx.complement(F)
    for d in range(1,n-1):
        a=rigid(G,d)[0]; b=indep(F,n-1-d); c+=1; s+=a; bad+=(a!=b)
print("duality checks",c,"rigid",s,"mismatches",bad,flush=True)
def parts(n,mx):
    if n==0: yield ()
    for a in range(min(n,mx),2,-1):
        for q in parts(n-a,a): yield (a,)+q
for n in range(3,27):
    cnt=0
    for t in parts(n,n):
        r=next(r for r in range(1,n) if r*(r+1)//2>=n)
        F=nx.disjoint_union_all([nx.cycle_graph(a) for a in t]); cnt+=1
        if not indep(F,r) : print("NOT SHARP",n,t,"r",r,flush=True)
    print(n,cnt,end="; ",flush=True)
print()
for n,D in [(40,2),(40,3),(48,3),(60,4),(64,4),(24,3),(24,5),(24,6),(26,7),(32,8),(20,5)]:
    r=next(r for r in range(1,n) if r*(r+1)//2>=n*D//2)
    print("random regular",n,D,"r",r,[indep(nx.random_regular_graph(D,n),r) for _ in range(5)],flush=True)
