import random, networkx as nx
def stats(n,E,lam):
    m=len(E); inc=[[] for _ in range(n)]
    for i,(a,b) in enumerate(E): inc[a].append((i,0)); inc[b].append((i,1))
    nxt={}
    for v in range(n):
        for k in range(3): nxt[inc[v][k]]=(inc[v][(k+1)%3],inc[v][(k+2)%3])
    tr=[[] for _ in range(m)]; vis=set(); f=0
    for i in range(m):
        for s in (0,1):
            for o in (0,1):
                if ((i,s),o) in vis: continue
                h,oo=(i,s),o
                while (h,oo) not in vis:
                    vis.add((h,oo)); e,sd=h; tr[e].append((f,sd))
                    o2=oo^lam[e]; g=(e,1-sd); vis.add((g,1-o2)); h=nxt[g][o2]; oo=o2
                f+=1
    r=g_=b=0
    for e in range(m):
        (f1,d1),(f2,d2)=tr[e]
        if f1!=f2: r+=1
        elif d1==d2: g_+=1
        else: b+=1
    return r,g_,b
if __name__=="__main__":
    random.seed(1)
    for n in (10,20,40,80):
        G=nx.random_regular_graph(3,n,seed=n); E=list(G.edges()); m=len(E)
        T=[0,0,0]; S=4000
        for _ in range(S):
            lam=[random.randint(0,1) for _ in E]; x=stats(n,E,lam)
            for i in range(3): T[i]+=x[i]
        print(n,m,"bad deficit m/3-E[bad] =",m/3-T[2]/S,"reg",T[0]/S,"good",T[1]/S,flush=True)
