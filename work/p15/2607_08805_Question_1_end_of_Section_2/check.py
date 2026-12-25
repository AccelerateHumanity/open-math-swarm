# independent re-check of cert.json (all n>28) and small.json; also direct test of the certificate for 29<=n<=70
import json
C=json.load(open('cert.json'));T=lambda L:[tuple(x) for x in L]
E0=[(0,0),(1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1)]
s=lambda a,b:(a[0]-b[0],a[1]-b[1]); det=lambda v,w:v[0]*w[1]-v[1]*w[0]
def works(n,t,S,P,Q):
    z=lambda w:(w[0]+w[1]*t)%n==0
    for X in(S+P,S+Q):
        for i,x in enumerate(X):
            for j,y in enumerate(X):
                if i!=j and any(z(s(s(x,y),e)) for e in E0): return False
    return len(P)<len(Q) and all(any(z(s(s(s(q,e),x),f)) for x in S+P for f in E0) for q in Q for e in E0)
known={(1,0),(0,1),(1,-1)}; mx=0; L=[(tuple(v),*map(T,g)) for v,g in C['cert']]
g0=tuple(map(T,C['g0']))
def bad(S,P,Q): return {s(s(x,y),e) for X in(S+P,S+Q) for x in X for y in X if x!=y for e in E0}
nk=lambda w:w in known or (-w[0],-w[1]) in known
for v,S,P,Q in L:
    assert len(P)<len(Q)
    for w in bad(S,P,Q):
        d=abs(det(v,w)); assert 0<d<=28 or nk(w),(v,w); 
        if not nk(w): mx=max(mx,d)
    for q in Q:
        for e in E0:
            assert any(s(s(s(q,e),x),f)==(k*v[0],k*v[1]) for x in S+P for f in E0 for k in range(-12,13)),(v,q,e)
    known.add(v)
assert all(nk(w) for w in bad(*g0)); print('cert ok, max det',mx,len(L))
for n in range(29,71):
    for t in range(2,n): assert any(works(n,t,*g) for g in [g0]+[l[1:] for l in L]),(n,t)
print('direct ok')
