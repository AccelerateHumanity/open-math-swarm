"""Independent recheck of the steps of the Lean disproof of Conjecture 4.5, arXiv:2310.02499."""
from itertools import product, permutations, combinations
from math import factorial as F, comb, exp
from fractions import Fraction as Q
PATS={(1,3,2),(2,1,3),(2,3,1),(3,1,2),(3,2,1)}
def rank(t):
    s=sorted(t); return tuple(s.index(x)+1 for x in t)
def parents(n):
    """all acyclic parent functions on range(n) (None = root), with ancestor lists (nearest first)"""
    for p in product([None]+list(range(n)),repeat=n):
        anc=[];ok=True
        for v in range(n):
            a=[];w=p[v]
            while w is not None and len(a)<=n: a.append(w); w=p[w]
            if len(a)>n: ok=False;break
            anc.append(a)
        if ok: yield p,anc
def avoids(anc,S,ks):
    for v,a in enumerate(anc):
        for k in ks:
            for c in combinations(a,k-1):
                if rank(tuple(reversed(c))+(v,)) in S: return False
    return True
def good(p):       # Lean: Good univ p
    return all(u is None or (u!=v and (v>u or (p[u] is None and v not in p))) for v,u in enumerate(p))
def tr(p,n):       # Lean: exists u, Tr univ u p
    return any(p[u] is None and all(p[v]==u for v in range(u)) and
        all(p[v] is not None and u<=p[v]<v for v in range(u+1,n)) for u in range(n))
t=[0]+[sum(F(j) for j in range(n)) for n in range(1,400)]
f=[1]
for m in range(399): f.append(sum(comb(m,k)*t[k+1]*f[m-k] for k in range(m+1)))
for n in range(1,7):
    tot=av=tav=g=trc=0
    for p,anc in parents(n):
        tot+=1; a=avoids(anc,PATS,[3]); tree=p.count(None)==1
        av+=a; tav+=a and tree
        assert a==good(p)==all(x<y for v,c in enumerate(anc) if len(c)>=2 for x,y in zip(c[1:]+[c[0]],c[:-1]+[v]))
        assert (a and tree)==tr(p,n)
    assert sum(1 for p in product([None]+list(range(n)),repeat=n) if good(p))==av  # Good forces acyclicity
    assert tot==(n+1)**(n-1) and av==f[n] and tav==t[n]; print(n,tot,av,tav)
# eps, e, b exactly
eps=[Q(sum(F(j) for j in range(k)),F(k)) for k in range(121)]
e=[Q(1)]
for m in range(120): e.append(sum(eps[k]*e[m-k] for k in range(m+1))/(m+1))
b=[];s=Q(0)
for x in e: s+=x; b.append(s)
assert all(eps[k]<=Q(3,k+1) for k in range(121))
assert all(b[m]==Q(f[m],F(m)) for m in range(121))
assert sum(eps[k]/(k+1) for k in range(121))<=6
assert all(f[n]<=403*t[n+1] and t[n+1]>=F(n) for n in range(399)) # e^6=403.43
print("ratios",{n:float(Q(f[n],t[n+1])) for n in(50,100,200,398)})
R=sum(1/(j*F(j)) for j in range(1,30)); print("int (e^u-1)/u =",R," limit",exp(R),"inverse",exp(-R))
# irredundance, coverage
def contains(p,q): return any(rank(c)==q for c in combinations(p,len(q)))
assert not any(contains(p,q) for p in PATS for q in PATS if p!=q)
print("starts min:",[p for p in PATS if p[0]==1],"max:",[p for p in PATS if p[0]==3])
S2={(2,1),(1,3,2)}
print("{21,132}:",[(sum(avoids(a,S2,[2,3]) for p,a in parents(n)),sum(avoids(a,S2,[2,3]) for p,a in parents(n) if p.count(None)==1)) for n in range(1,6)])
