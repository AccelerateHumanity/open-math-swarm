"""Self-contained check from the definition. S = 12 elements at positions 1..12, a disjoint union of chains
of sizes 2,3,2,3,2 (d weakly decreasing inside each block). Bruhat order: x<=y iff every decreasingly
sorted prefix of x is entrywise >= that of y. mu by the defining recursion on [a,b]."""
BL=[2,3,2,3,2]
a=(5,3, 6,3,1, 4,2, 5,3,0, 3,1)
b=(3,1, 5,3,0, 4,2, 6,3,1, 5,3)
def pre(d): return [sorted(d[:k],reverse=True) for k in range(1,len(d)+1)]
def leq(x,y): return all(p>=q for u,v in zip(pre(x),pre(y)) for p,q in zip(u,v))
def interval(a,b,BL):
    m=len(a); PA,PB=pre(a),pre(b); ends=set(); s=0
    for l in BL: ends.add(s); s+=l
    out=[]
    def rec(z,left):
        k=len(z)
        if k==m: out.append(tuple(z)); return
        for v in sorted(set(left)):
            if k not in ends and z[-1]<v: continue
            w=z+[v]; s=sorted(w,reverse=True)
            if all(p>=q>=r for p,q,r in zip(PA[k],s,PB[k])):
                l=list(left); l.remove(v); rec(w,l)
    rec([],list(a)); return out
def mobius(I):
    P={z:pre(z) for z in I}; I=sorted(I,key=lambda z:-sum(map(sum,P[z]))); mu={}; nz=[]
    for z in I:
        Q=[v for u in P[z] for v in u]
        s=sum(m for m,p in nz if all(i>=j for i,j in zip(p,Q)))
        mu[z]=-s if mu else 1
        if mu[z]: nz.append((mu[z],Q))
    return mu
if __name__=="__main__":
    assert leq(a,b)
    I=interval(a,b,BL); mu=mobius(I)
    from collections import Counter
    print("size of [a,b]:",len(I),"mu(a,b) =",mu[b],"values on [a,b]:",dict(Counter(mu.values())))
