"""Independent check of the definition of D(G), literally: <H,K>=G and the set HK != G.
Exact clique numbers of A4 (paper, Remark 6.1: 5), S4, A5, S5, plus degenerate cases."""
from itertools import permutations
from ortools.sat.python import cp_model
def run(name,n,even):
    P=list(permutations(range(n)))
    sgn=lambda p: sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))%2
    P=[p for p in P if not(even and sgn(p))]
    ix={p:i for i,p in enumerate(P)}; N=len(P)
    T=[[ix[tuple(a[i] for i in b)] for b in P] for a in P]
    e=ix[tuple(range(n))]
    def close(g):
        S={e}; fr=[e]
        while fr:
            x=fr.pop()
            for s in g:
                y=T[x][s]
                if y not in S: S.add(y); fr.append(y)
        return frozenset(S)
    subs={close([])}; todo=list(subs)
    while todo:
        H=todo.pop()
        for g in range(N):
            if g not in H:
                K=close(list(H)+[g])
                if K not in subs: subs.add(K); todo.append(K)
    V=[H for H in subs if 1<len(H)<N]
    m=cp_model.CpModel(); x=[m.NewBoolVar('') for _ in V]; E=0
    for i in range(len(V)):
        for j in range(i):
            adj=len(close(V[i]|V[j]))==N and len({T[a][b] for a in V[i] for b in V[j]})!=N
            E+=adj
            if not adj: m.AddBoolOr([x[i].Not(),x[j].Not()])
    # valid cuts: a clique has at most one member inside any one proper subgroup
    for M in V: m.AddAtMostOne(x[i] for i in range(len(V)) if V[i]<=M)
    m.Maximize(sum(x)); s=cp_model.CpSolver(); s.parameters.num_workers=2; s.parameters.max_time_in_seconds=600
    r=s.Solve(m); print(name,'order',N,'vertices',len(V),'edges',E,'omega',s.ObjectiveValue(),s.StatusName(r),flush=True)
run('S2',2,False); run('A3',3,True); run('S3',3,False); run('A4',4,True); run('S4',4,False); run('A5',5,True); run('S5',5,False)
