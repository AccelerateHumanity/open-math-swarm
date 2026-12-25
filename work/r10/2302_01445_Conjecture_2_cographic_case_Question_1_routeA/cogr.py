"""Cographic / graphic test: G = union of two edge-disjoint spanning trees A,B on n vertices.
P[a] = set of B-edges whose A-path uses a.  cographic matroid M*(G) = binary [I | P^T-type] with
M[a] = bitmask of b with a in path_A(b) (A and B are bases of M*(G)); graphic uses the transpose."""
import random,sys,time
from satp import solve
def rtree(n,rng,kind):
    if kind=='path':
        p=list(range(n));rng.shuffle(p);return [(p[i],p[i+1]) for i in range(n-1)]
    if kind=='star':
        c=rng.randrange(n);return [(c,v) for v in range(n) if v!=c]
    if kind=='cat':
        p=list(range(n));rng.shuffle(p);k=max(2,n//2);return [(p[i],p[i+1]) for i in range(k-1)]+[(p[rng.randrange(k)],p[j]) for j in range(k,n)]
    # random (Pruefer / random attachment)
    p=list(range(n));rng.shuffle(p);return [(p[i],p[rng.randrange(i)]) for i in range(1,n)]
def pathA(A,n,u,v):
    adj={i:[] for i in range(n)}
    for k,(x,y) in enumerate(A):adj[x].append((y,k));adj[y].append((x,k))
    par={u:None};st=[u]
    while st:
        x=st.pop()
        for y,k in adj[x]:
            if y not in par:par[y]=(x,k);st.append(y)
    s=0;x=v
    while par[x]:s|=1<<par[x][1];x=par[x][0]
    return s
def mats(A,B,n):
    r=n-1;P=[pathA(A,n,u,v) for (u,v) in B]   # P[b] = mask over A
    cog=[sum(1<<b for b in range(r) if P[b]>>a&1) for a in range(r)]
    return cog,P
if __name__=='__main__':
    n,seed,N,which=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),sys.argv[4]
    rng=random.Random(seed)
    for t in range(N):
        while 1:
            A=rtree(n,rng,rng.choice(['path','star','cat','rnd','rnd']));B=rtree(n,rng,rng.choice(['path','star','cat','rnd','rnd']))
            if not set(map(frozenset,A))&set(map(frozenset,B)):break
        cog,gr=mats(A,B,n);M=cog if which=='cog' else gr
        tt=time.time();s,x=solve(M)
        if s!='SAT' or t%20==0:print(n,which,s,round(time.time()-tt,2),A,B,flush=True)
