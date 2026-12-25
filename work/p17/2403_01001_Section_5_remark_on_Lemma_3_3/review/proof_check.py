"""Independent recheck: enumerate ALL source sequences directly from the definition
(F_r = F_{r-1} | spread(F_{r-1}) | {s_r}, s_r not in F_{r-1}); no pruning, no state sets."""
from itertools import product, combinations
def fires(E, s):
    F=[frozenset()]
    for x in s:
        P=F[-1]
        F.append(P | {v for e in E if len(e)>1 for v in e if e-{v}<=P} | {x})
    return F
def sequences(V,E,k):
    """burning sequences of length k; also the largest |F_k| over valid sequences"""
    good=[];m=0
    for s in product(sorted(V),repeat=k):
        F=fires(E,s)
        if all(s[i] not in F[i] for i in range(k)):
            m=max(m,len(F[k]))
            if V<=F[k]: good.append(s)
    return good,m
def b(V,E):
    k=1
    while not sequences(V,E,k)[0]: k+=1
    return k
def comps(V,E):
    p={v:v for v in V}
    def f(v):
        while p[v]!=v: v=p[v]
        return v
    for e in E:
        l=list(e)
        for u in l[1:]: p[f(u)]=f(l[0])
    d={}
    for v in V: d.setdefault(f(v),set()).add(v)
    return [frozenset(c) for c in d.values()]
def report(name,V,E):
    V=frozenset(V);E=[frozenset(e) for e in E];C=comps(V,E)
    bs=[b(c,[e for e in E if e<=c]) for c in C]
    return b(V,E),sum(bs)-len(C)+1,sorted(bs)
if __name__=="__main__":
    V=frozenset(range(5));E=[frozenset(e) for e in ((0,1),(1,2),(2,3))]
    for k in range(4):
        g,m=sequences(V,E,k); print("P4+K1 length",k,"burning sequences",len(g),"max burned",m,g[:6])
    print("1,4,3 works:",(1,4,3) in sequences(V,E,3)[0])
    print("P4+K1 (b, bound, component b):",report("",V,E))
    print("C4+K1:",report("",range(5),[(0,1),(1,2),(2,3),(0,3)]))
    print("{0,1},{0,1,2}+K1:",report("",range(4),[(0,1),(0,1,2)]))
    print("2P4+K1:",report("",range(9),[(0,1),(1,2),(2,3),(4,5),(5,6),(6,7)]))
    print("P9+K1:",report("",range(10),[(i,i+1) for i in range(8)]))
    for n in range(2,6):
        al=list(combinations(range(n-1),2)); t=0;bad={}
        for m in range(1<<len(al)):
            Ed=[al[i] for i in range(len(al)) if m>>i&1]
            if len({v for e in Ed for v in e})!=n-1: continue
            t+=1; x=report("",range(n),Ed)
            if x[0]>x[1]:
                key=(len(Ed),x[0]-x[1]); bad[key]=bad.get(key,0)+1
        print("graphs n =",n,"with exactly one isolated vertex:",t,"violations {(edges,excess):count}",bad)
