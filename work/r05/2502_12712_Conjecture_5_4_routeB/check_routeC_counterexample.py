import itertools,functools
G=[(1,1,0),(2,0,1),(0,2,1),(0,0,2)]
inI=lambda u:any(all(u[i]>=g[i] for i in range(3)) for g in G)
def in2I(u):return any(inI(tuple(u[i]-g[i] for i in range(3))) for g in G if all(u[i]>=g[i] for i in range(3)))
for m in (6,7):
    a=(m,m,3*m+1)
    atoms=[u for u in itertools.product(range(m+1),range(m+1),range(3*m+2)) if inI(u) and not in2I(u)]
    atoms.sort()
    @functools.lru_cache(None)
    def f(rem,k,idx):
        if k==0: return [()] if rem==(0,0,0) else []
        out=[]
        for i in range(idx,len(atoms)):
            u=atoms[i]
            if all(u[j]<=rem[j] for j in range(3)):
                for t in f(tuple(rem[j]-u[j] for j in range(3)),k-1,i): out.append((u,)+t)
        return out
    print(m,f(a,m+1,0))
