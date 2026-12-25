"""Literal evaluation of the Lean definitions over ALL labelled graphs on n vertices (n<=7):
sigmaT = sum over u<v of |d(u)-d(v)|^p; antiregular = exactly n-1 distinct degrees.
Works on degree vectors, collected edge by edge from every labelled graph."""
from itertools import combinations
for n in range(1,8):
    # set of degree vectors of all labelled graphs = reachable by choosing each edge or not
    S={(0,)*n}
    for u,v in combinations(range(n),2):
        S|={tuple(d+(i==u or i==v) for i,d in enumerate(t)) for t in S}
    seqs={tuple(sorted(t)) for t in S}
    anti={t for t in seqs if len(set(t))==n-1}
    row=[]
    for name,p in [("1/n",1/n)]+[(str(c),c) for c in (.01,.1,.3,.5,.585,.7,.9,.99,.999,1.0,1.01,1.2,1.5,2)]:
        f=lambda t:sum(abs(a-b)**p if a!=b else 0 for a,b in combinations(t,2))
        val={t:f(t) for t in seqs}; m=max(val.values())
        arg={t for t in seqs if val[t]>m-1e-9}
        row.append((name, bool(anti) and anti<=arg, arg==anti))
    print(n,len(seqs),sorted(anti)); print("   (p, all antiregular maximal, only antiregular maximal):",row)
