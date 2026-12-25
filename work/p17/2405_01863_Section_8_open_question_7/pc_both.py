# Colourings of K on P u C (alternating path x..y starting red, alternating cycle C) having no
# red-start alternating Hamilton x-y path: list the patterns of colours between C and P.
import sys, itertools
from pysat.solvers import Cadical153
m,r=int(sys.argv[1]),int(sys.argv[2]); cap=int(sys.argv[3])
P=list(range(2*r+1)); C=[2*r+1+i for i in range(2*m)]; N=2*r+1+2*m
var={}
for a,b in itertools.combinations(range(N),2): var[a,b]=var[b,a]=len(var)//2+1
S=Cadical153()
for i in range(2*r): S.add_clause([var[i,i+1]*(1 if i%2==0 else -1)])   # true = red
for i in range(2*m): S.add_clause([var[C[i],C[(i+1)%(2*m)]]*(1 if i%2==0 else -1)])
y=2*r
fixed={}
for i in range(2*r): fixed[frozenset((i,i+1))]= i%2==0
for i in range(2*m): fixed[frozenset((C[i],C[(i+1)%(2*m)]))]= i%2==0
cnt=0
def rec(path,used,cl):
    global cnt
    red=(len(path)%2==1)==START
    u=path[-1]
    for v in range(1,N):
        if used>>v&1: continue
        if v==y and len(path)!=N-1: continue
        e=fixed.get(frozenset((u,v)))
        if e is not None and e!=red: continue
        l=cl if e is not None else cl+[-var[u,v] if red else var[u,v]]
        if len(path)==N-1: S.add_clause(l); cnt+=1
        else: rec(path+[v],used|1<<v,l)
START=True; rec([0],1,[]); START=False; rec([0],1,[])
print("clauses",cnt,flush=True)
X=[var[c,p] for p in P for c in C]
if len(sys.argv)>4:
    S.add_clause([var[c,0] for c in C]) if sys.argv[4]=='xr' else [S.add_clause([-var[c,0]]) or S.add_clause([var[c,2*r]]) for c in C]
k=0; pats=[]
while S.solve():
    M=set(l for l in S.get_model() if l>0)
    pat=[''.join('R' if var[c,p] in M else 'b' for c in C) for p in P]
    k+=1; pats.append(pat); print(k,' '.join(pat),flush=True)
    S.add_clause([-v if v in M else v for v in X])
    if k>=cap: break
print("patterns",k,"complete" if k<cap else "capped")
