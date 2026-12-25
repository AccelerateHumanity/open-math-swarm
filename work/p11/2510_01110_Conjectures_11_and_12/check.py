"""Independent check of the proof (1-based labels as in the paper).
 n = 4, 6, 8, 10: (1) switch-reachability equals the rank criterion, for all pairs;
 (2) whenever the criterion fails for (N, M), the explicit graph G of the write-up contains M, has a
 weakly decreasing degree sequence >= 1, and the counting inequality excludes N;
 n = 4, 6 only: (3) brute force over all graphs that N <= M is the rank criterion."""
import itertools, sys
def pms(v):
    if not v: yield (); return
    a=v[0]
    for b in v[1:]:
        for r in pms([x for x in v[1:] if x!=b]): yield ((a,b),)+r
def partner(M):
    d={}
    for a,b in M: d[a]=b; d[b]=a
    return d
def k(m,n,i,j): return sum(1 for c in range(j+1,n+1) if m[c]<=i)
def switches(M):
    S=set(M)
    for e,f in itertools.combinations(M,2):
        w,x,y,z=sorted(e+f); R=S-{e,f}
        if (w,x) in S: new=[((w,y),(x,z)),((w,z),(x,y))]
        elif (w,y) in S: new=[((w,z),(x,y))]
        else: new=[]
        for p in new: yield tuple(sorted(R|set(p)))
def build(m,n,i,j,ip):
    A=set()
    def add(a,b): A.add((min(a,b),max(a,b)))
    for a in range(1,ip+1):
        for b in range(a+1,j+1): add(a,b)
    for a in range(1,i+1):
        for c in range(j+1,n+1):
            if not(a==i and m[c]>i): add(a,c)
    W=[b for b in range(ip+1,j+1) if m[b]<=ip]
    assert len(W)%2==0
    for t in range(0,len(W),2): add(W[t],W[t+1])
    for v in m: add(v,m[v])
    return A
def deg(A,n):
    d=[0]*(n+1)
    for a,b in A: d[a]+=1; d[b]+=1
    return d[1:]
for n in (4,6,8,10):
    P=[tuple(sorted(M)) for M in pms(list(range(1,n+1)))]
    m={M:partner(M) for M in P}
    IJ=sorted(((i,j) for j in range(1,n) for i in range(1,j+1)),key=lambda t:t[1]-t[0])
    K={M:tuple(k(m[M],n,i,j) for i,j in IJ) for M in P}
    down={}
    def reach(M):
        if M not in down:
            s={M}
            for N in switches(M): s|=reach(N)
            down[M]=s
        return down[M]
    cache={}; used=0
    for M in P:
        R=reach(M)
        for N in P:
            viol=next((t for t in range(len(IJ)) if K[N][t]<K[M][t]),None)
            assert (viol is None)==(N in R)
            if viol is None: continue
            i,j=IJ[viol]; mm=m[M]
            E=sum(1 for b in range(i+1,j+1) if mm[b]<=j)
            ip=i if E%2==0 else i+1
            if ip>i: assert mm[i+1]<=j and j>=i+3
            if (M,i,j,ip) in cache: continue
            cache[M,i,j,ip]=1; used+=1
            A=build(mm,n,i,j,ip); d=deg(A,n)
            assert all(d[t]>=d[t+1] for t in range(n-1)) and d[-1]>=1
            # sum_{A} d - sum_{C} d = i(j-1) - #{c>j : m(c)>i}
            assert sum(d[:i])-sum(d[j:])==i*(j-1)-(n-j-k(mm,n,i,j))
    print(n,len(P),"pairs",len(P)**2,"related",sum(map(len,down.values())),"separating graphs",used,"ok",flush=True)
    if n<=6:
        E=list(itertools.combinations(range(1,n+1),2)); real={M:set() for M in P}
        idx={e:t for t,e in enumerate(E)}; mask={M:sum(1<<idx[e] for e in M) for M in P}
        for g in range(1<<len(E)):
            d=[0]*(n+1)
            for t,(a,b) in enumerate(E):
                if g>>t&1: d[a]+=1; d[b]+=1
            d=tuple(d[1:])
            if d[-1]<1 or any(d[t]<d[t+1] for t in range(n-1)): continue
            for M in P:
                if g&mask[M]==mask[M]: real[M].add(d)
        assert all((real[M]<=real[N])==(N in down[M]) for M in P for N in P)
        print("  brute force agrees")
