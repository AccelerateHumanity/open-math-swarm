"""All subgroups of A5,S5,L2(7) by brute force; graph D(G); exact clique number."""
import sys, itertools, networkx as nx
def mul(a,b): return tuple(a[i] for i in b)
def gen(gs,n):
    e=tuple(range(n)); S={e}; fr=[e]
    while fr:
        nf=[]
        for x in fr:
            for g in gs:
                y=mul(x,g)
                if y not in S: S.add(y); nf.append(y)
        fr=nf
    return frozenset(S)
def subs(G,n):
    cyc={gen([g],n) for g in G}; allS=set(cyc); fr=list(cyc)
    while fr:
        nf=[]
        for H in fr:
            for C in cyc:
                if not C<=H:
                    K=gen(list(H)+list(C),n)
                    if K not in allS: allS.add(K); nf.append(K)
        fr=nf
    return allS
def cyc(n,*cs):
    p=list(range(n))
    for c in cs:
        for i in range(len(c)): p[c[i]]=c[(i+1)%len(c)]
    return tuple(p)
Gs={'A5':([cyc(5,(0,1,2)),cyc(5,(0,1,2,3,4))],5),'S5':([cyc(5,(0,1)),cyc(5,(0,1,2,3,4))],5),
'L27':([cyc(7,(0,1,2,3,4,5,6)),tuple(2*i%7 for i in range(7)),cyc(7,(1,2),(3,6))],7)}
for nm in (sys.argv[1:] if __name__=="__main__" else []):
    g,n=Gs[nm]; G=gen(g,n); L=[H for H in subs(G,n) if 1<len(H)<len(G)]
    L.sort(key=lambda H:(len(H),sorted(H)))
    maxl=[H for H in L if not any(H<K for K in L)]
    ab=[sum(1<<i for i,M in enumerate(maxl) if H<=M) for H in L]
    E=[(i,j) for i in range(len(L)) for j in range(i) if ab[i]&ab[j]==0 and len(L[i])*len(L[j])!=len(G)*len(L[i]&L[j])]
    gr=nx.Graph(); gr.add_nodes_from(range(len(L))); gr.add_edges_from(E)
    print(nm,len(G),'vertices',len(L),'edges',len(E),flush=True)
    from ortools.sat.python import cp_model
    m=cp_model.CpModel(); x=[m.NewBoolVar('') for _ in L]
    es=set(E)
    for i in range(len(L)):
        for j in range(i):
            if (i,j) not in es: m.AddBoolOr([x[i].Not(),x[j].Not()])
    for M in range(len(maxl)): m.AddAtMostOne(x[i] for i in range(len(L)) if ab[i]>>M&1)
    m.Maximize(sum(x)); s=cp_model.CpSolver(); s.parameters.num_workers=2; s.parameters.max_time_in_seconds=600
    r=s.Solve(m); C=[i for i in range(len(L)) if s.Value(x[i])]
    print(' omega',s.ObjectiveValue(),'bound',s.BestObjectiveBound(),s.StatusName(r))
    for i in C:
        o={}
        for h in L[i]:
            k=1;y=h
            while y!=tuple(range(n)): y=mul(y,h);k+=1
            o[k]=o.get(k,0)+1
        print('  ',len(L[i]),o,[sorted(t) for t in {frozenset(h[p] for h in L[i]) for p in range(n)}])
