"""Read lines 'graph6 d_0 .. d_n' and determine which domination polynomials have an
elementary abelian 2-group as Galois group; print square classes of the splitting field."""
import sys, cypari2, networkx as nx
pari = cypari2.Pari(); pari.allocatemem(3*10**8)
def sqfree(d):
    d=int(d); s=-1 if d<0 else 1; d=abs(d); r=1; p=2
    f=pari.factor(d)
    for pr,e in zip(f[0],f[1]):
        if int(e)%2: r*=int(pr)
    return s*r
cache={}
def fieldclasses(coefs):
    key=tuple(coefs)
    if key in cache: return cache[key]
    f=pari('Pol(%s,x)'%str(list(reversed(coefs))))
    fac=pari.factor(f)[0]
    classes=set()
    ok=True
    for g in fac:
        d=int(pari.poldegree(g))
        if d==1: continue
        if d==2:
            classes.add(sqfree(pari.poldisc(g))); continue
        if d & (d-1): ok=False; break
        g=pari.polredbest(g)
        # K=Q[x]/g is multiquadratic iff it has exactly d-1 quadratic subfields
        q=pari.nfsubfields(g,2)
        cl=set(sqfree(pari.nfdisc(s[0])) for s in q)
        # rank of quadratic subfields span must be log2 d
        import math
        if (len(cl)+1)!=d: ok=False; break
        classes|=cl
    res=(ok,classes)
    cache[key]=res; return res
def rank(classes):
    # F2 rank of squareclasses (vectors over primes and sign)
    rows=[]
    for c in classes:
        v=set()
        if c<0: v.add(-1)
        for pr in pari.factor(abs(c))[0] if abs(c)>1 else []: v.add(int(pr))
        rows.append(frozenset(v))
    basis=[]
    for r in rows:
        r=set(r)
        for b in basis:
            piv=max(b, key=lambda t:(t!=-1, t))
            if piv in r: r^=b
        if r: basis.append(r)
    return len(basis)
def covered(g6):
    G=nx.from_graph6_bytes(g6.encode())
    N={v:set(G[v])|{v} for v in G}
    return [v for v in G if any(N[u]<=N[v] for u in G[v])]
if __name__=="__main__":
    allcl=set(); allcl_cov=set(); seen={}
    for line in sys.stdin:
        parts=line.split(); g6=parts[0]; c=[int(t) for t in parts[1:]]
        ok,cl=fieldclasses(c)
        if not ok or not cl: continue
        cov=covered(g6)
        key=tuple(sorted(cl))
        if key not in seen or (cov and not seen[key][1]):
            seen[key]=(g6,bool(cov),c)
    for key,(g6,cov,c) in sorted(seen.items(), key=lambda kv:(-len(kv[0]),kv[0])):
        print(g6, "covered" if cov else "NOcover", "classes",list(key), "coefs",c)
        allcl|=set(key)
        if cov: allcl_cov|=set(key)
    print("ALL classes",sorted(allcl),"rank",rank(allcl))
    print("covered classes",sorted(allcl_cov),"rank",rank(allcl_cov))
