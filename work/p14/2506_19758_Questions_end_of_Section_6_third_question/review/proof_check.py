"""Independent recheck: nilpotent graphs built from the definition (generated subalgebra,
lower central series), no use of 'nilpotent iff commuting'."""
from itertools import product, combinations
from collections import Counter

def setup(n,q,c):
    # c[(i,j)] for i<j : structure vector
    V=list(product(range(q),repeat=n))
    def br(x,y):
        r=[0]*n
        for (i,j),v in c.items():
            t=(x[i]*y[j]-x[j]*y[i])%q
            if t:
                for k in range(n): r[k]+=t*v[k]
        return tuple(a%q for a in r)
    return V,br
def jacobi(n,q,br):
    e=[tuple(int(i==j) for j in range(n)) for i in range(n)]
    for a,b,c in combinations(e,3):
        s=[sum(t)%q for t in zip(br(a,br(b,c)),br(b,br(c,a)),br(c,br(a,b)))]
        if any(s): return False
    return True
def reduce_basis(vs,q):
    B=[] # list of (pivot, vec), kept so each new vector is reduced by all
    for v in vs:
        v=list(v)
        for p,b in B:
            if v[p]:
                f=v[p]; v=[(s-f*t)%q for s,t in zip(v,b)]
        p=next((i for i,t in enumerate(v) if t),None)
        if p is not None:
            inv=pow(v[p],-1,q); B.append((p,[t*inv%q for t in v]))
    return [tuple(b) for _,b in B]
def gen(vs,br,q):
    B=reduce_basis(vs,q)
    while True:
        N=reduce_basis(B+[br(a,b) for a,b in combinations(B,2)],q)
        if len(N)==len(B): return B
        B=N
def nilp(S,br,q):
    T=S
    while T:
        N=reduce_basis([br(a,b) for a in S for b in T],q)
        if len(N)==len(T): return False
        T=N
    return True
def graph(V,br,q):
    ok={}
    for i,x in enumerate(V):
        for y in V[i:]:
            ok[x,y]=ok[y,x]=nilp(gen([x,y],br,q),br,q)
    nil={x for x in V if all(ok[x,y] for y in V)}
    vert=[x for x in V if x not in nil]
    adj={x:[y for y in vert if y!=x and ok[x,y]] for x in vert}
    return nil,vert,adj
def comps_bip(vert,adj):
    col={};sizes=[];bip=True
    for s in vert:
        if s in col: continue
        col[s]=0;st=[s];k=1
        while st:
            x=st.pop()
            for y in adj[x]:
                if y not in col: col[y]=1-col[x];st.append(y);k+=1
                elif col[y]==col[x]: bip=False
        sizes.append(k)
    return bip,Counter(sizes)
cross3={(1,2):(1,0,0),(0,2):(0,-1,0),(0,1):(0,0,1)}
W={k:v+(0,) for k,v in cross3.items()}
tests={'W=K+F2':(4,2,W),'K':(3,2,cross3),'so3(F3)=sl2(F3)':(3,3,cross3),
 'sl2(F3) e,f,h':(3,3,{(0,1):(0,0,1),(0,2):(-2,0,0),(1,2):(0,2,0)}),
 'r2(F2)':(2,2,{(0,1):(0,1)}),'r2(F3)':(2,3,{(0,1):(0,1)}),
 't(2,F2)':(3,2,{(0,1):(0,1,0)})}
for name,(n,q,c) in tests.items():
    V,br=setup(n,q,c); assert jacobi(n,q,br)
    whole=nilp(gen([tuple(int(i==j) for j in range(n)) for i in range(n)],br,q),br,q)
    nil,vert,adj=graph(V,br,q)
    print(name,'nilpotent:',whole,'|L|',len(V),'nil',sorted(nil),'vertices',len(vert),
      'edges',sum(map(len,adj.values()))//2,'bipartite, component sizes',comps_bip(vert,adj))
    if name[0]=='W':
        assert all(adj[x]==[x[:3]+(1-x[3],)] for x in vert)
        # the two finite facts decided by the kernel, and the comm. criterion
        add=lambda *a: tuple(sum(t)%q for t in zip(*a)); z0=(0,)*4
        for x in V:
            for y in V:
                b=br(x,y); assert nilp(gen([x,y],br,q),br,q)==(b==z0)
                if b!=z0:
                    us=[x,y,add(x,y),add(x,b),add(y,b),add(x,y,b)]
                    ws=[b,br(x,b),br(y,b),br(add(x,y),b)]
                    assert any(w!=z0 and br(u,br(u,w))==w for u in us for w in ws)
        assert all(x[3]!=y[3] for x in vert for y in vert if x!=y and br(x,y)==z0)
        print('  W.key, W.key2, criterion rechecked')
# all brackets, dimension 3 over F2, and dimension 2 over F2,F3,F5
for n,q in ((2,2),(2,3),(2,5),(3,2)):
    pr=list(combinations(range(n),2)); cnt=Counter()
    for vals in product(range(q),repeat=n*len(pr)):
        c={p:vals[n*i:n*i+n] for i,p in enumerate(pr)}
        V,br=setup(n,q,c)
        if not jacobi(n,q,br): continue
        nil,vert,adj=graph(V,br,q)
        if vert:
            b,s=comps_bip(vert,adj)
            if b: cnt[str(dict(s))]+=1
    print('all brackets n,q',n,q,dict(cnt))
