"""Checks for Question 4.1 of arXiv:2512.15461. Vertices 1..n, edges (x,y), x<y.
No separated pair <=> all edges cover a common gap (p,p+1) (Helly), so each
largest pattern is computed exactly, per gap."""
import sys, itertools
from bisect import bisect_left
import networkx as nx
def lis(pairs):                     # strict chain in both coordinates, with witness size
    pairs=sorted(pairs,key=lambda e:(e[0],-e[1])); t=[]
    for _,b in pairs:
        i=bisect_left(t,b); t[i:i+1]=[b]
    return len(t)
def cross(E,n): return max(lis([e for e in E if e[0]<=p<e[1]]) for p in range(1,n))
def nest(E,n):  return max(lis([(x,-y) for x,y in E if x<=p<y]) for p in range(1,n))
def nonsep(E,n):
    b=0
    for p in range(1,n):
        g=nx.Graph(); F=[(x,y) for x,y in E if x<=p<y]
        if F:
            g.add_edges_from(F); b=max(b,len(nx.bipartite.maximum_matching(g,{x for x,_ in F}))//2)
    return b
def G(n,k):
    m=(k-1)//2; L=2*m if k%2 else k-1; E=[]
    for x in range(1,n+1):
        for y in range(x+1,n+1):
            if x<=m or y>n-m or y-x<=L or (k%2==0 and y-x==k and (x-m)%2==1): E.append((x,y))
    return E
def g(n,k): return 2*(k-1)*n-(k-1)*(2*k-1) if k%2 else (2*k-3)*n+(n+1)//2-2*(k-1)**2
def h(n,k):
    r=(n+1)%k; v=3*(k-1)*n-(2*k-1-r)*(k-1+r); assert v%2==0; return v//2
def block(n,k):                     # the paper's non-separated construction, clique of k-1+r first
    s=k-1+(n+1)%k; E=set(itertools.combinations(range(1,s+1),2))
    while s<n:
        s+=k; E|=set(itertools.combinations(range(s-2*k+2,s+1),2))
    return E
def main():
    # sanity: pattern functions against brute force on random small graphs
    import random
    random.seed(1)
    def typ(e,f):
        (a,b),(c,d)=sorted((e,f))
        return 'S' if b<c else ('N' if d<b else 'C')
    for _ in range(300):
        n=7;E=[e for e in itertools.combinations(range(1,8),2) if random.random()<.5]
        if not E: continue
        best={'N':1,'C':1,'NC':1}
        for r in (2,3):
            for M in itertools.combinations(E,r):
                if len({v for e in M for v in e})<2*r: continue
                T={typ(a,b) for a,b in itertools.combinations(M,2)}
                for q in best:
                    if T<=set(q): best[q]=r
        assert (nest(E,n),cross(E,n),nonsep(E,n))==(best['N'],best['C'],best['NC'])
    for k in range(3,10):
        for n in range(2*k,2*k+19):
            E=G(n,k); assert len(E)==len(set(E))==g(n,k),(n,k)
            assert nest(E,n)<k and cross(E,n)<k
            assert g(n,k)>h(n,k)
            B=block(n,k); assert len(B)==h(n,k) and nonsep(B,n)<k
    print("constructions, sizes and strict inequality: ok, k=3..9, n=2k..2k+18")
def exact(n,k,mode):                # optimum by lazily added forbidden matchings
    from ortools.sat.python import cp_model
    P=list(itertools.combinations(range(1,n+1),2)); m=cp_model.CpModel()
    v={e:m.NewBoolVar(str(e)) for e in P}; m.Maximize(sum(v.values()))
    for S in itertools.combinations(range(1,n+1),2*k):
        L,R=S[:k],S[k:]
        perms=[R,R[::-1]] if mode=='NC' else itertools.permutations(R)
        for q in perms: m.AddBoolOr([v[a,b].Not() for a,b in zip(L,q)])
    s=cp_model.CpSolver(); s.parameters.num_workers=2; s.parameters.max_time_in_seconds=400
    st=s.Solve(m); return int(s.ObjectiveValue()), s.StatusName(st), int(s.BestObjectiveBound())
if len(sys.argv)==1: main()
else:
    for k,N in ((3,range(6,11)),(4,range(8,13)),(5,(10,11)),(6,(12,13,14))):
        for n in N:
            print("k",k,"n",n,"left",exact(n,k,'NC'),"construction",g(n,k),flush=True)
            if k==3 or (k==4 and n<=9): print("     right",exact(n,k,'NS'),"formula",h(n,k),flush=True)
