# Independent recheck. (1) plain exact cover over all allowed subsets, branching on the element
# with the fewest options; (2) SAT enumeration with blocking clauses, stopped at LIMIT solutions.
import sys
from itertools import combinations
from pysat.solvers import Cadical153, Glucose4
def subsets(n):
    out=[]; pw=[3**t for t in range(20) if 3**t<=3*n]
    for s in pw:
        if s<=n: out.append((s,))
        for a in range(1,n+1):
            b=s-a
            if a<b<=n: out.append((a,b))
            for b in range(a+1,n+1):
                c=s-a-b
                if c<=b: break
                if c<=n: out.append((a,b,c))
    return out
def cover(n):
    if n<=30: # subset list checked against brute force
        P={3**t for t in range(9)}
        assert sorted(subsets(n))==sorted(c for k in (1,2,3) for c in combinations(range(1,n+1),k) if sum(c) in P)
    S=subsets(n); by={x:[s for s in S if x in s] for x in range(1,n+1)}
    res=[]
    def rec(free,cur):
        if not free: res.append(sorted(cur)); return
        best=None
        for x in free:
            o=[s for s in by[x] if all(y in free for y in s)]
            if best is None or len(o)<len(best): best=o
            if not o: return
        for s in best: rec(free-set(s),cur+[s])
    rec(frozenset(range(1,n+1)),[]); return res
def sat(n,limit):
    S=subsets(n); g=Glucose4(); by={x:[] for x in range(1,n+1)}
    for i,s in enumerate(S,1):
        for x in s: by[x].append(i)
    nv=len(S)
    for l in by.values():
        g.add_clause(l)
        # sequential at-most-one
        prev=None
        for v in l:
            nv+=1
            g.add_clause([-v,nv])
            if prev: g.add_clause([-prev,nv]); g.add_clause([-prev,-v])
            prev=nv
    k=0
    while k<limit and g.solve():
        m=[v for v in g.get_model()[:len(S)] if v>0]
        assert sorted(x for v in m for x in S[v-1])==list(range(1,n+1))
        k+=1; g.add_clause([-v for v in m])
    return k
r=cover(21); print("n=21:",len(r)); [print(p) for p in r]
print("exact cover counts n<=28:",{n:len(cover(n)) for n in range(1,29)},flush=True)
for n in range(1,61): 
    k=sat(n,3)
    if k<=2: print("SAT: at most 2 at n =",n,"count",k,flush=True)
print("SAT done for n<=60",flush=True)
