"""Literal enumeration of the Lean structure Sub/IsCopy against embeddings/|Aut F| on small random hosts."""
import itertools as I, random
random.seed(1)
def iso(V,A,k,F):
    if len(V)!=k or len(A)!=len(F): return False
    return any(all(((p[x],p[y]) in A)==((x,y) in F) for x in range(k) for y in range(k)) for p in I.permutations(V))
def lean_deg(n,G,k,F):
    d=[0]*n
    for r in range(n+1):
        for V in I.combinations(range(n),r):
            E=[a for a in G if a[0] in V and a[1] in V]
            for s in range(len(E)+1):
                for A in I.combinations(E,s):
                    if iso(V,set(A),k,F):
                        for v in V: d[v]+=1
    return d
def emb_deg(n,G,k,F):
    copies={(frozenset(p),frozenset((p[x],p[y]) for x,y in F)) for p in I.permutations(range(n),k) if all((p[x],p[y]) in G for x,y in F)}
    return [sum(v in V for V,_ in copies) for v in range(n)]
pats=[(3,{(0,1),(1,2)}),(3,{(0,1),(0,2)}),(3,{(1,0),(2,0)}),(3,{(0,1),(1,2),(2,0)}),(3,{(0,1),(1,2),(0,2)}),(4,{(0,1),(1,2),(2,3)}),(4,{(0,1),(0,2),(0,3)})]
c=0
for _ in range(25):
    n=5; G=set()
    for u,v in I.combinations(range(n),2):
        t=random.random()
        if t<.4: G.add((u,v))
        elif t<.8: G.add((v,u))
    for k,F in pats:
        a,b=lean_deg(n,G,k,F),emb_deg(n,G,k,F); assert a==b,(G,F,a,b); c+=1
print("agree on",c,"pattern/host pairs")
