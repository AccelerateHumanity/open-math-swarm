"""Independent check of Question 4.2 from Definitions 1.1, 1.3, 1.4 of arXiv:2512.15461.
(a) Lean-style relations (interval sets in {0..n-1}) agree with the paper's, all pairs, n<=8.
(b) exact ex_<(n,{Nest,Cross,Sep}-M_k) by CP-SAT, one clause per ordered copy.
(c) the graph of solution.lean, rebuilt from its definition, tested by brute force."""
from itertools import combinations
from ortools.sat.python import cp_model
def rel(e,f):
    A=set(range(e[0],e[1]+1));B=set(range(f[0],f[1]+1))
    return 'S' if not A&B else 'N' if A<=B or B<=A else 'C'
def copies(n,k):
    # unique ordered graph of each type on 2k increasing vertices
    P={'N':[(i,2*k-1-i) for i in range(k)],'C':[(i,k+i) for i in range(k)],'S':[(2*i,2*i+1) for i in range(k)]}
    for t,p in P.items():
        for v in combinations(range(n),2*k): yield t,tuple((v[a],v[b]) for a,b in p)
def viaLean(n,k):
    E=list(combinations(range(n),2));out=set()
    for M in combinations(E,k):
        if len({v for e in M for v in e})<2*k: continue
        r={rel(e,f) for e,f in combinations(M,2)}
        if len(r)==1: out.add((r.pop(),frozenset(M)))
    return out
for n,k in [(6,3),(7,3),(8,3),(8,4)]:
    assert viaLean(n,k)=={(t,frozenset(M)) for t,M in copies(n,k)}
print('HasMatching = ordered copies: ok')
def ex(n,k,T=150):
    m=cp_model.CpModel();x={e:m.NewBoolVar(str(e)) for e in combinations(range(n),2)}
    for t,M in copies(n,k): m.AddBoolOr([x[e].Not() for e in M])
    m.Maximize(sum(x.values()));s=cp_model.CpSolver();s.parameters.max_time_in_seconds=T;s.parameters.num_workers=2
    st=s.Solve(m);return s.StatusName(st),int(s.ObjectiveValue()),s.BestObjectiveBound()
def pt(n,k,j): return j*(n+1)//k if n+1<=k*k else n+1-k if j==k-1 else j*k
def Ed(n,k,u,w):
    return any(u<=pt(n,k,j)<=w for j in range(1,k)) and (not u+k<=w or u<=k//2 or n-(k-1-k//2)<w) and not(k>=4 and w==u+1 and k<=u and u+k<=n)
for k,N in [(3,range(6,14)),(4,range(8,13)),(5,range(10,13))]:
    for n in N:
        E={(u-1,w-1) for u,w in combinations(range(1,n+1),2) if Ed(n,k,u,w)}
        bad=any(all(e in E for e in M) for t,M in copies(n,k))
        print('graph',k,n,'edges',len(E),'(k-1)n',(k-1)*n,'contains forbidden:',bad,flush=True)
        assert not bad and len(E)>(k-1)*n
for k,n in [(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(4,8),(4,9)]: print('ex',k,n,ex(n,k),'(k-1)n',(k-1)*n,flush=True)
