"""Independent recheck of the counterexample (own backtracking; no graph library)."""
from itertools import combinations, permutations, product
def mk(V,adj): return [sum(1<<j for j,y in enumerate(V) if adj(x,y)) for x in V]
D=list(product((0,1),repeat=2))
dl=lambda x,y:(x[0]|y[1]) and (y[0]|x[1])
VG=[(x,k) for x in D for k in range(3)]
g=lambda u,v:bool(dl(u[0],v[0])) and u[1]!=v[1]
G=mk(VG,g); n=12
nb=lambda i:[j for j in range(n) if G[i]>>j&1]
p4=lambda i,j:abs(i-j)==1
print("degrees",{D[i//3]:bin(G[i]).count("1") for i in range(12)})
assert all(G[i]>>j&1==G[j]>>i&1 for i in range(12) for j in range(12))
assert not any(G[i]>>i&1 for i in range(12))            # loopless
assert len(set(G))==12                                  # twin-free
def bip(A):
    return any(all(not A[i]>>j&1 or (c>>i&1)!=(c>>j&1) for i in range(len(A)) for j in range(len(A))) for c in range(1<<len(A)))
assert not bip(G)
def step(s): return {j for i in s for j in nb(i)}
for i in range(12):
    s={i}
    for _ in range(4): s=step(s)
    assert len(s)==12                                    # walks of length 4
def isos(A):
    """all automorphisms of a (possibly looped) graph given by bitmasks"""
    m=len(A); deg=[bin(a).count("1") for a in A]
    order=[]; left=set(range(m))
    while left:
        b=max(left,key=lambda v:(sum(A[v]>>u&1 for u in order),deg[v],-v)); order.append(b); left.remove(b)
    f=[None]*m; used=[0]*m; out=[]
    def rec(t):
        if t==m: out.append(tuple(f)); return
        v=order[t]
        for w in range(m):
            if not used[w] and deg[w]==deg[v] and A[v]>>v&1==A[w]>>w&1 and all(A[v]>>u&1==A[w]>>f[u]&1 for u in order[:t]):
                f[v]=w; used[w]=1; rec(t+1); used[w]=0; f[v]=None
    rec(0); return out
def comp(auts,r):  # number of componentwise automorphisms; vertex index = u*r+i
    c=0
    for f in auts:
        if all(f[u*r+i]//r==f[u*r]//r and f[u*r+i]%r==f[i]%r for u in range(len(f)//r) for i in range(r)): c+=1
    return c
a=isos(G); print("|Aut G|",len(a))
for name,r,h in(("K2",2,lambda i,j:i!=j),("P4",4,p4)):
    W=[(u,i) for u in VG for i in range(r)]
    X=isos(mk(W,lambda x,y:g(x[0],y[0]) and h(x[1],y[1])))
    print("|Aut(G x %s)|"%name,len(X),"componentwise:",comp(X,r))
# the explicit map of the Lean file
ell=lambda i:int(i in(1,2)); side=lambda i:int(i in(1,3)); mk4={(0,0):0,(1,1):1,(0,1):2,(1,0):3}
def tw(x):
    ((p,q),k),i=x
    return (((p,ell(i)),k),mk4[1,q]) if side(i) else (((ell(i),q),k),mk4[0,p])
W=[(u,i) for u in VG for i in range(4)]; E=lambda x,y:g(x[0],y[0]) and p4(x[1],y[1])
assert all(tw(tw(x))==x for x in W) and all(E(x,y)==E(tw(x),tw(y)) for x in W for y in W)
print("tw is an involutive automorphism;",W[0],"->",tw(W[0]),";",W[2],"->",tw(W[2]))
# P4 = B x D with |B|=|D|=2: which D occur (all looped graphs on two vertices)
P=mk(range(4),p4); two=[(l0,e,l1) for l0,e,l1 in product((0,1),repeat=3)]
ad=lambda t:(lambda i,j:t[1] if i!=j else t[0] if i==0 else t[2])
S=list(product((0,1),repeat=2)); occ=set()
for B in two:
    for T in two:
        M=[[ad(B)(x[0],y[0]) and ad(T)(x[1],y[1]) for y in S] for x in S]
        if any(all(bool(M[q[i]][q[j]])==p4(i,j) for i in range(4) for j in range(4)) for q in permutations(range(4))): occ.add(T)
print("order-2 factors (loop0,edge,loop1) of P4:",sorted(occ))
# G = A x L: 6-set S of vertices (x,a) and matching x -> (x,b) with
# N(x,a) = N(x,b) minus S, (x,a) never adjacent to (y,a), (x,a)~(y,b) iff (x,b)~(y,b)  [exhaustive]
cnt=ind=0
for S in combinations(range(12),6):
    m=sum(1<<i for i in S)
    if any(G[i]&m for i in S): continue
    ind+=1; R=[i for i in range(12) if i not in S]
    for q in permutations(R):
        if all(G[S[i]]>>q[j]&1==G[q[i]]>>q[j]&1==G[q[i]]>>S[j]&1 for i in range(6) for j in range(6)): cnt+=1
print("independent 6-sets",ind,"decompositions G = A x L:",cnt)
# finite lemmas bot_min, bot_up
v0=VG.index(((0,0),0))
assert [v for v in range(12) if G[v]&~G[v0]==0]==[v0]
for v in range(12):
    if v!=v0 and G[v0]&~G[v]==0:
        d=G[v]&~G[v0]; assert any(d>>x&1 and d>>y&1 and G[x]>>y&1 for x in range(12) for y in range(12))
print("all assertions passed")
