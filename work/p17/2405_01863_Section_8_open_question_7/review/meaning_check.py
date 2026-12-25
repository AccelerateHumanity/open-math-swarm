"""Literal evaluation of Swarm.Statement for small n (all labelled R), compared with an
edge-colour reading of the paper's question. Also records vacuity for odd n."""
from itertools import combinations, permutations
def run(n):
    N=2*n+1; E=list(combinations(range(N),2)); cnt=0; bad=0; differ=0
    for mask in range(1<<len(E)):
        if bin(mask).count('1')*2!=N*n: continue
        R=[[False]*N for _ in range(N)]
        for k,(a,b) in enumerate(E):
            if mask>>k&1: R[a][b]=R[b][a]=True
        if any(sum(r)!=n for r in R): continue
        # complement degree as in Lean: w != v and not R v w
        assert all(sum(1 for w in range(N) if w!=v and not R[v][w])==n for v in range(N))
        cnt+=1
        lean=set(); paper=set()
        for l in permutations(range(N)):
            if all(R[l[i]][l[i+1]]==(not R[l[i+1]][l[i+2]]) for i in range(N-2)): lean.add((l[0],l[-1]))
            c=['red' if R[l[i]][l[i+1]] else 'blue' for i in range(N-1)]
            if all(c[i]!=c[i+1] for i in range(N-2)): paper.add((l[0],l[-1]))
        differ+=lean!=paper
        bad+=any((x,y) not in lean for x in range(N) for y in range(N) if x!=y)
    print(f"n={n} N={N}: colourings satisfying hypothesis={cnt}, failing={bad}, readings differ={differ}")
for n in (0,1,2,3): 
    if n==3: print("n=3: hypothesis impossible (7*3 odd)"); continue
    run(n)
