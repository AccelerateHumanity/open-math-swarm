"""Compare the Lean definitions (read literally) with the paper's (root-to-leaf sequences).
Lean side: all simple graphs on n labels, acyclic, all root sets with exactly one root per component,
IsAncestor via the path from a root, Contains via maps v with consecutive-ancestor and order-iff.
Paper side: parent functions without cycles; pattern containment in root-to-vertex label sequences."""
from itertools import combinations, permutations, product
def lean_forests(n):
    E=list(combinations(range(n),2))
    for m in range(max(n,1)):
        for es in combinations(E,m):
            c=list(range(n)); ok=True
            for a,b in es:
                if c[a]==c[b]: ok=False;break
                x,y=c[a],c[b]; c=[y if t==x else t for t in c]
            if not ok: continue
            adj={v:[] for v in range(n)}
            for a,b in es: adj[a].append(b);adj[b].append(a)
            for R in product([0,1],repeat=n):
                R=[v for v in range(n) if R[v]]
                if sorted(c[r] for r in R)!=sorted(set(c)): continue
                anc=set()
                for r in R:
                    st=[(r,[r])]
                    while st:
                        v,p=st.pop()
                        anc|={(u,v) for u in p if u!=v}
                        st+=[(w,p+[w]) for w in adj[v] if w not in p]
                yield anc
def lean_contains(n,anc,pi):
    k=len(pi)
    return any(all((v[i],v[i+1]) in anc for i in range(k-1)) and
      all((v[i]<v[j])==(pi[i]<pi[j]) for i in range(k) for j in range(k)) for v in product(range(n),repeat=k))
def paper_forests(n):
    for p in product(range(-1,n),repeat=n):
        paths=[];ok=True
        for v in range(n):
            s=[v]
            while p[s[-1]]>=0 and len(s)<=n: s.append(p[s[-1]])
            if len(s)>n: ok=False;break
            paths.append(s[::-1])
        if ok: yield paths
def paper_contains(paths,pi):
    k=len(pi)
    if k==0: return True
    for s in paths:
        for t in combinations(s,k):
            r=sorted(t)
            if tuple(r.index(x) for x in t)==pi: return True
    return False
pats=[p for k in range(4) for p in permutations(range(k))]
for n in range(6):
    L=list(lean_forests(n)); P=list(paper_forests(n))
    from collections import Counter
    # joint distribution of the set of contained patterns: determines f_n(S) for all S of these patterns
    a=Counter(tuple(lean_contains(n,x,q) for q in pats) for x in L)
    b=Counter(tuple(paper_contains(x,q) for q in pats) for x in P)
    assert a==b and len(L)==len(P)==((n+1)**(n-1) if n else 1)
    print(n,len(L),{''.join(str(i+1) for i in q) or 'empty':sum(c for t,c in a.items() if not t[j]) for j,q in enumerate(pats)})
