# Independent test, directly from the definition, of F_p minus {0} coloured by m-th power cosets.
for p,m in [(41,4),(71,5),(157,6)]:
    g=next(g for g in range(2,p) if len({pow(g,k,p) for k in range(p-1)})==p-1)
    c=[None]*p
    for k in range(p-1): c[pow(g,k,p)]=k%m
    assert all(c[x]==c[-x%p] for x in range(1,p))
    V=range(1,p); ok=True; used=set()
    N=[[sum(1<<y for y in V if y!=x and c[(x-y)%p]==a) for a in range(m)] for x in range(p)]
    for x in V:
        for y in V:
            if x==y: continue
            d=c[(x-y)%p]; used.add(d)
            for a in range(m):
                for b in range(m):
                    ok&=bool(N[x][a]&N[y][b])==(not(a==b==d))
    print("colours",m,"atoms",m+1,"points",len(V),"ok",ok and len(used)==m)
