"""Independent check of the poset D_S(33211) (chain on positions 2,3,4) under several readings of 'Bruhat order'.
Orders: closure = reflexive transitive closure of exchanges on S_5.lam (the Lean definition);
strong = projection-type criterion: min-length representatives compared by the tableau criterion;
weakL/weakR = containment of inversion sets (positions / values) of min-length representatives (Def 1.15 read literally)."""
from itertools import permutations, combinations
def minrep(d):   # sigma[i] = index in lam+ of entry i, equal entries increasing (minimal length)
    lam=sorted(d,reverse=True); used={}; s=[]
    for x in d:
        k=used.get(x,0); s.append(lam.index(x)+k); used[x]=k+1
    return tuple(s)
def strong(a,b):
    a,b=minrep(a),minrep(b)
    return all(x<=y for k in range(1,len(a)+1) for x,y in zip(sorted(a[:k]),sorted(b[:k])))
def invpos(s): return {(i,j) for i,j in combinations(range(len(s)),2) if s[i]>s[j]}
def invval(s): return {(s[j],s[i]) for i,j in combinations(range(len(s)),2) if s[i]>s[j]}
weakP=lambda a,b: invpos(minrep(a))<=invpos(minrep(b))
weakV=lambda a,b: invval(minrep(a))<=invval(minrep(b))
def closure(O):
    up={}
    for a in sorted(O):      # an up-step decreases the word lexicographically
        s={a}
        for i,j in combinations(range(len(a)),2):
            if a[i]>a[j]:
                b=list(a); b[i],b[j]=b[j],b[i]; s|=up[tuple(b)]
        up[a]=s
    return lambda a,b: b in up[a]
def analyse(P,le):
    lt={(a,b) for a in P for b in P if a!=b and le(a,b)}
    cov={a:[b for b in P if (a,b) in lt and not any((a,c) in lt and (c,b) in lt for c in P)] for a in P}
    ch=[]
    def rec(c):
        if not cov[c[-1]]: ch.append(frozenset(c))
        for b in cov[c[-1]]: rec(c+[b])
    for a in P:
        if not any((b,a) in lt for b in P): rec([a])
    def ok(j,used):
        I={j&i for i in used}
        return all(len(s)==len(j)-1 for s in I if not any(s<t for t in I))
    seen={frozenset()}; layer=[frozenset()]
    for _ in ch:
        nxt=set()
        for u in layer:
            for j in ch:
                if j not in u and (not u or ok(j,u)): nxt.add(u|{j})
        layer=list(nxt)
    return len(P),sorted(map(len,ch)),bool(layer)
for lam,rel in [((3,2,2,1),[(1,2)]),((3,3,2,1,1),[(2,3),(3,4)]),((3,2,2,2,1),[(1,2),(4,5)])]:
    O=set(permutations(lam)); cl=closure(O)
    P=sorted((d for d in O if all(d[i-1]>=d[j-1] for i,j in rel)),reverse=True)
    assert all(cl(a,b)==strong(a,b) for a in O for b in O)
    print(lam,rel,"closure==strong Bruhat on whole orbit")
    for n,le in [("closure",cl),("weak by positions",weakP),("weak by values",weakV)]:
        print("  ",n,"size, chain sizes, shellable:",analyse(P,le))
