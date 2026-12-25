"""Literal transcription of the definitions IsPM, Realizes, Preceq, Replace, IsSwitch of solution.lean
(vertices 0..n-1), compared with an independent transcription of the paper's definitions (switch as a
symmetric difference that is a 4-cycle) and with the paper's M_4 list and M_6 example. n = 0, 2, 4, 6."""
import itertools
s=lambda a,b: frozenset((a,b))
for n in (0,2,4,6):
    E=[s(a,b) for a,b in itertools.combinations(range(n),2)]; ix={e:t for t,e in enumerate(E)}
    P=[frozenset(c) for c in itertools.combinations(E,n//2) if all(sum(v in e for e in c)==1 for v in range(n))]
    mask={M:sum(1<<ix[e] for e in M) for M in P}
    R={M:set() for M in P}
    ends=[tuple(e) for e in E]
    for g in range(1<<len(E)):
        d=[0]*n
        for t,(a,b) in enumerate(ends):
            if g>>t&1: d[a]+=1; d[b]+=1
        if any(d[i]<d[i+1] for i in range(n-1)) : continue   # Antitone; zeros allowed on purpose here
        for M in P:
            if g&mask[M]==mask[M]: R[M].add(tuple(d))
    assert all(min(d)>=1 for M in P for d in R[M] if d)      # so "all d_i >= 1" costs nothing
    pre={(N,M) for N in P for M in P if R[M]<=R[N]}
    def lean(N,M):
        for w,x,y,z in itertools.combinations(range(n),4):
            for e,e2,f,f2 in ((s(w,x),s(y,z),s(w,y),s(x,z)),(s(w,y),s(x,z),s(w,z),s(x,y)),(s(w,x),s(y,z),s(w,z),s(x,y))):
                if e in M and e2 in M and N==(M-{e,e2})|{f,f2}: return True
        return False
    def paper(N,M):
        if len(N^M)!=4: return False
        V=sorted(set().union(*(N^M)))
        if len(V)!=4: return False
        w,x,y,z=V; p1={s(w,x),s(y,z)}; p2={s(w,y),s(x,z)}; p3={s(w,z),s(x,y)}
        return (M-N,N-M) in ((p1,p2),(p2,p3),(p1,p3))
    sw={(N,M) for N in P for M in P if lean(N,M)}
    assert sw=={(N,M) for N in P for M in P if paper(N,M)}
    assert sw<=pre                                          # Lemma 10(b)
    reach={(M,M) for M in P}
    while True:
        new=reach|{(N,M) for (N,K) in sw for (K2,M) in reach if K==K2}
        if new==reach: break
        reach=new
    c11=pre==reach; c12=all(N==M for N,M in pre if (M,N) in pre)
    print("n",n,"matchings",len(P),"relations",len(pre),"switches",len(sw),"conj 11",c11,"conj 12",c12)
    f=lambda *es: frozenset(s(a-1,b-1) for a,b in es)
    if n==4:
        M1,M2,M3=f((1,4),(2,3)),f((1,3),(2,4)),f((1,2),(3,4))
        assert R[M3]=={(1,)*4,(2,)*4,(3,)*4}; assert R[M2]-R[M3]=={(2,2,1,1),(3,3,2,2)}; assert R[M1]-R[M2]=={(3,2,2,1)}
        assert sw=={(M2,M3),(M1,M2),(M1,M3)}; print("  paper's M_4 lists agree")
    if n==6:
        X,Y=f((1,6),(2,4),(3,5)),f((1,5),(2,6),(3,4))
        a,b=(5,3,3,3,3,1),(5,5,3,3,2,2)
        assert a in R[X] and a not in R[Y] and b in R[Y] and b not in R[X]; print("  paper's M_6 incomparable pair agrees")
