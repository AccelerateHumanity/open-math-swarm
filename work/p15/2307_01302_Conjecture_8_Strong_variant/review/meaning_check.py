"""Compare, for every map on n<=6 points, a literal evaluation of the Lean definitions
(periodicPts, minimalPeriod, EqvGen component, deficiency) with a graph-theoretic reading of
the paper's condition (3) (weak components of D(t), SCCs = cycles, via networkx)."""
import itertools, networkx as nx
def lean3(t):
    n=len(t)
    def mp(x):                      # minimalPeriod, 0 if not periodic
        y=x
        for k in range(1,n+1):
            y=t[y]
            if y==x: return k
        return 0
    per=[mp(x) for x in range(n)]
    lab=list(range(n))              # EqvGen of p -> t p
    ch=True
    while ch:
        ch=False
        for p in range(n):
            m=min(lab[p],lab[t[p]])
            if lab[p]!=m or lab[t[p]]!=m: lab[p]=lab[t[p]]=m; ch=True
    return any(any(lab[r]==lab[c] and per[r]>0 and per[r]<=2 for r in range(n)) and
               all(per[s]>0 for q in range(n) if lab[q]!=lab[c] for s in range(n) if lab[s]==lab[q])
               for c in range(n))
def paper3(t):
    G=nx.DiGraph(list(enumerate(t)))
    info=[]
    for C in nx.weakly_connected_components(G):
        cyc=[S for S in nx.strongly_connected_components(G.subgraph(C)) if len(S)>1 or t[min(S)] in S]
        assert len(cyc)==1
        info.append((len(cyc[0]),len(cyc[0])==len(C)))
    return any(info[i][0]<=2 and all(info[j][1] for j in range(len(info)) if j!=i) for i in range(len(info)))
for n in range(1,7):
    tot=diff=yes=nonperm=d2=0
    for t in itertools.product(range(n),repeat=n):
        a,b=lean3(t),paper3(t); tot+=1; diff+=a!=b; yes+=a
        r=len(set(t)); nonperm+=a and r<n; d2+=a and r<n-1
    print(f"n={n} maps={tot} disagreements={diff} type3={yes} nonpermutational={nonperm} deficiency>=2: {d2}")
f2l=(1,0,3,3,0); f2r=(3,0,3,4,0)
print("Figure 2 letters a satisfy (3)?",lean3(f2l),lean3(f2r))
