"""One semigroup separating several ~_k at once: 0-direct union of (Z/3^m,*) for m=2,3,4.
Natural conjugacy is computed from (1.8) by brute force with S^1 (adjoined identity)."""
MS=(2,3,4)
els=[0]+[(m,x) for m in MS for x in range(1,3**m)]
def mul(p,q):
    if p==1: return q
    if q==1: return p
    if p==0 or q==0 or p[0]!=q[0]: return 0
    x=p[1]*q[1]%3**p[0]
    return (p[0],x) if x else 0
S1=[1]+els
def natconj(a,b):
    G=[g for g in S1 if mul(a,g)==mul(g,b)]
    H=[h for h in S1 if mul(b,h)==mul(h,a)]
    return any(mul(mul(h,a),g)==b and mul(mul(g,b),h)==a for g in G for h in H)
def pw(a,k):
    r=1
    for _ in range(k): r=mul(r,a)
    return r
def C(a,k): return pw(a,k)==pw(a,k+1)!=pw(a,k-1)
def rel(a,b,k): return natconj(a,b) or (C(a,k) and C(b,k) and natconj(pw(a,k),pw(b,k)))
for m in MS:
    ks=[k for k in range(2,8) if rel((m,3),(m,3**m-3),k)]
    print(m,ks); assert ks==[m]
