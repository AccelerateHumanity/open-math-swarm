# Independent finite checks on the counterexample, directly from Definitions 1.4-1.6.
from itertools import combinations, permutations
import random
E=[frozenset(map(int,s)) for s in "0134 0234 1234 0125 5689 5789 6789".split()]
V=range(10)
assert all(len(e)==4 for e in E) and len(set(E))==7
comp={0}
for _ in V: comp|={v for e in E if e&comp for v in e}
print("connected",comp==set(V))
br={}
for m in range(1024):
    A=frozenset(v for v in V if m>>v&1)
    c=[e for e in E if e&A and e-A]
    if len(c)==1: br.setdefault("".join(map(str,sorted(c[0]))),[]).append((sorted(A),len(c[0]&A)))
print("1-bridges",br)
# brute force: greedy H-free saturations on n vertices, tested for connectedness (1-tight)
def embeds(G,f):
    """copy of H0 in G+f using f: backtracking over edges of H0"""
    adj=G|{f}
    order=[4,5,6,3,0,1,2]
    for i in range(7):
        rest=sorted((j for j in range(7) if j!=i),key=lambda j:-len(E[j]&E[i]))
        for p in permutations(f):
            if go(dict(zip(sorted(E[i]),p)),rest,adj): return True
    return False
def go(phi,rest,G):
    if not rest: return True
    j=max(rest,key=lambda j:sum(v in phi for v in E[j]))
    r2=[x for x in rest if x!=j]
    dom=sorted(E[j]); fix={phi[v] for v in dom if v in phi}; free=[v for v in dom if v not in phi]
    used=set(phi.values())
    for g in G:
        if fix<=g and not ((g-fix)&used):
            for p in permutations(g-fix):
                q=dict(phi); q.update(zip(free,p))
                if go(q,r2,G): return True
    return False
def conn(G,n):
    c=set(next(iter(G)))
    for _ in range(n): c|={v for e in G if e&c for v in e}
    return len(c)==n
random.seed(1)
for n in (10,11):
    for start in ("disjoint cliques","random"):
        ok=0; T=3
        for t in range(T):
            # the natural would-be non-tight example: two disjoint cliques, then saturate
            G=set()
            if start!="random":
                G={frozenset(c) for c in combinations(range(5),4)}|{frozenset(c) for c in combinations(range(5,n),4)}
            L=[frozenset(c) for c in combinations(range(n),4) if frozenset(c) not in G]; random.shuffle(L)
            for f in L:
                if not embeds(G,f): G.add(f)
            ok+=conn(G,n)
        print(n,start,"saturated graphs 1-tight:",ok,"/",T,"last size",len(G),flush=True)
