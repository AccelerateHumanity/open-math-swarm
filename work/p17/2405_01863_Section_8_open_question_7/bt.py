# pure bipartite tournament on P u C, X = even; arcs; no Ham path x->y nor y->x (if both). patterns of arcs P-C
import sys, itertools
from pysat.solvers import Cadical153
m,r,both=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3])
n0=2*r+1;N=n0+2*m; side=[i%2 for i in range(n0)]+[(i+1)%2 for i in range(2*m)]  # c_0 in Y
var={};k=0
for a,b in itertools.combinations(range(N),2):
    if side[a]!=side[b]: k+=1; var[a,b]=k; var[b,a]=-k
fx=set((i,i+1) for i in range(2*r))|set((n0+i,n0+(i+1)%(2*m)) for i in range(2*m))
S=Cadical153()
for e in fx: S.add_clause([var[e]])
def go(s,t):
    def rec(u,used,c,cl):
        for v in range(N):
            if used>>v&1 or side[v]==side[u] or (v,u) in fx: continue
            if v==t and c!=N-1: continue
            l=cl if (u,v) in fx else cl+[-var[u,v]]
            if c==N-1: S.add_clause(l)
            else: rec(v,used|1<<v,c+1,l)
    rec(s,1<<s,1,[])
go(0,2*r)
if both: go(2*r,0)
prs=[(p,c) for p in range(n0) for c in range(n0,N) if (p,c) in var]
cnt=0
while S.solve():
    M=set(S.get_model()); cnt+=1
    print(cnt,' '.join(''.join('.' if (p,c) not in var else '>' if var[p,c] in M else '<' for c in range(n0,N)) for p in range(n0)))
    S.add_clause([-var[e] if var[e] in M else var[e] for e in prs])
print("total",cnt)
