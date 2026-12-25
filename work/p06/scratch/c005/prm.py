# Compare B_r(q,d,m) (San-Jose, arXiv 2611.08203, (6.3)-(6.4)) with exact GHWs of PRM_q(d,m), q prime, small cases.
import sys, itertools
from math import comb
def sig(i,q):
    s=0
    while i: s+=i%q; i//=q
    return s
def A(t,D,q): return sum(1 for i in range(t) if sig(i,q)<=D) if D>=0 else 0
def p(s,q): return 0 if s<0 else (q**(s+1)-1)//(q-1)
def kd(m,d,q): return sum(A(q**j,d-1,q) for j in range(m+1))
def h(n,d,q):
    if d<=0 or n<=0: return 0
    s=0
    while q**(s+1)<=n: s+=1
    a=n//q**s; b=n-a*q**s
    if b<=p(s-1,q): return A(a*q**s,d,q)+h(b,d-q+1,q)
    return min(A(n,d,q), kd(s,d,q)+A(n-p(s,q),d-1,q))
def B(r,q,d,m):
    k=kd(m,d,q)
    return p(m,q)-max(n for n in range(p(m,q)+1) if h(n,d,q)<=k-r)
def points(q,m):
    pts=[]
    for v in itertools.product(range(q),repeat=m+1):
        nz=[x for x in v if x]
        if nz and next(x for x in v if x)==1: pts.append(v)
    return pts
def exact(q,d,m):
    pts=points(q,m); N=len(pts)
    mons=[e for e in itertools.product(range(d+1),repeat=m+1) if sum(e)==d]
    vecs=[]
    for P in pts:
        vecs.append([ (lambda e: (eval_m(P,e,q)))(e) for e in mons])
    # remove dependent columns -> code dimension
    k=rank(vecs,q)
    # DFS over closed sets: best[hval]=max |Z| with H_Z = hval
    best={}
    seen=set()
    def closure(basis,Z):
        Zs=set(Z)
        for i in range(N):
            if i not in Zs and inspan(basis,vecs[i],q): Zs.add(i)
        return frozenset(Zs)
    stack=[(frozenset(),[])]
    seen.add(frozenset())
    while stack:
        Z,basis=stack.pop()
        hv=len(basis)
        if best.get(hv,-1)<len(Z): best[hv]=len(Z)
        for i in range(N):
            if i in Z: continue
            nb=addvec(basis,vecs[i],q)
            Z2=closure(nb,Z|{i})
            if Z2 in seen: continue
            seen.add(Z2); stack.append((Z2,nb))
    # e_r = max |Z| with k - H_Z >= r
    res=[]
    for r in range(1,k+1):
        e=max(sz for hv,sz in best.items() if k-hv>=r)
        res.append(N-e)
    return k,res,len(seen)
def eval_m(P,e,q):
    v=1
    for x,a in zip(P,e): v=v*pow(x,a,q)%q
    return v
def reduce(basis,v,q):
    v=list(v)
    for piv,row in basis:
        if v[piv]:
            c=v[piv]
            v=[(x-c*y)%q for x,y in zip(v,row)]
    return v
def inspan(basis,v,q): return not any(reduce(basis,v,q))
def addvec(basis,v,q):
    w=reduce(basis,v,q)
    if not any(w): return basis
    piv=next(i for i,x in enumerate(w) if x); inv=pow(w[piv],q-2,q); w=[x*inv%q for x in w]
    nb=[]
    for pv,row in basis:
        if row[piv]:
            c=row[piv]; row=[(x-c*y)%q for x,y in zip(row,w)]
        nb.append((pv,row))
    return nb+[(piv,w)]
def rank(vs,q):
    b=[]
    for v in vs: b=addvec(b,v,q)
    return len(b)
if __name__=="__main__":
    for q,m,dmax in [(2,2,3),(2,3,4),(3,2,4),(2,4,5),(3,3,6)]:
        for d in range(1,dmax+1):
            k,res,nc=exact(q,d,m)
            Bs=[B(r,q,d,m) for r in range(1,k+1)]
            assert k==kd(m,d,q),(k,kd(m,d,q))
            print(q,m,d,'k',k,'closed',nc,'OK' if res==Bs else 'MISMATCH',res if res!=Bs else '', Bs if res!=Bs else '',flush=True)
