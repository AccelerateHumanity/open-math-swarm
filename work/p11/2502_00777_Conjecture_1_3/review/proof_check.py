"""Independent recheck for the PROOF review of the disproof of Conjecture 1.3 (arXiv:2502.00777).
Part 1: the two examples, using words only (Tits/Matsumoto: closure under braid moves; no matrices, no roots).
Part 2: whole groups, elements = orbit of a generic point (floating point), literal definition of A(w).
Part 3: brute-force test of the lemmas in the proof of Conjecture 1.2 in small groups (A3, B3, H3)."""
from math import cos,pi
from collections import Counter
import itertools
def mat(n,edges):
    m=[[1 if i==j else 2 for j in range(n)] for i in range(n)]
    for i,j,k in edges: m[i][j]=m[j][i]=k
    return m
H3=mat(3,[(0,1,3),(1,2,5)]); F4=mat(4,[(0,1,3),(1,2,4),(2,3,3)])
A3=mat(3,[(0,1,3),(1,2,3)]); B3=mat(3,[(0,1,3),(1,2,4)])
H4=mat(4,[(0,1,3),(1,2,3),(2,3,5)]); E6=mat(6,[(0,1,3),(1,2,3),(2,3,3),(3,4,3),(2,5,3)])
# ---- Part 1
def cls(M,w):
    """all words reachable by braid moves; None if a repeated letter ii occurs (then not reduced)"""
    seen={w}; st=[w]
    while st:
        x=st.pop()
        for p in range(len(x)-1):
            i,j=x[p],x[p+1]
            if i==j: return None
            m=M[i][j]; b=tuple([i,j][k%2] for k in range(m))
            if x[p:p+m]==b:
                y=x[:p]+tuple([j,i][k%2] for k in range(m))+x[p+m:]
                if y not in seen: seen.add(y); st.append(y)
    return seen
def words(M,w):
    out=[]
    while w:
        C=cls(M,w); assert C is not None,"not reduced"
        inv={}
        for x in C:
            for k in range(1,len(x)+1):
                P=cls(M,x[:k])
                if x[:k][::-1] in P: inv[min(P)]=x[k:]
        k=max(map(len,inv)); top=[a for a in inv if len(a)==k]
        assert len(top)==1
        print('   rest',w,'reduced words',len(C),'involution prefixes',sorted(inv,key=len),'ancestor',top[0])
        out.append(top[0]); w=inv[top[0]]
    return out
for nm,M,w in (('H3',H3,(1,2,1,2,0,1,2)),('F4',F4,(0,2,1,3,2,1,0))):
    d=words(M,w); print(nm,w,'->',d,'involution length',len(d),'rank',len(M),flush=True)
# ---- Part 2
def group(M):
    n=len(M); B=[[-cos(pi/M[i][j]) if i!=j else 1. for j in range(n)] for i in range(n)]
    # w <-> coordinates (w^-1.f)(alpha_j) of a generic dominant functional f; right mult by s_i acts on them
    start=tuple(1+0.1234567*i+0.01*i*i for i in range(n))
    key=lambda v: tuple(round(x*1e5) for x in v)
    def r(v,i): return tuple(v[j]-2*B[i][j]*v[i] for j in range(n))
    L=[start]; idx={key(start):0}; ln=[0]; wd=[()]; R=[]
    for a,v in enumerate(L):
        row=[]
        for i in range(n):
            u=r(v,i); k=key(u); b=idx.get(k)
            if b is None:
                for dk in itertools.product((-1,0,1),repeat=n):   # rounding guard
                    b=idx.get(tuple(x+y for x,y in zip(k,dk)))
                    if b is not None: break
            if b is None: b=idx[k]=len(L); L.append(u); ln.append(ln[a]+1); wd.append(wd[a]+(i,))
            row.append(b)
        R.append(row)
    return n,R,ln,wd
def whole(nm,M,order):
    n,R,ln,wd=group(M); N=len(R); assert N==order,(nm,N)
    def mulw(a,w):
        for i in w: a=R[a][i]
        return a
    inv=[mulw(0,w[::-1]) for w in wd]
    # prefixes of w = down-set for right weak order (remove right descents)
    A=[None]*N; il=[0]*N; bad=0
    for w in range(1,N):
        if inv[w]==w: S={w}
        else:
            S=set()
            for i in range(n):
                u=R[w][i]
                if ln[u]<ln[w] and u: S|=A[u]
            m=max(ln[x] for x in S); S={x for x in S if ln[x]==m}
        A[w]=S; bad+=len(S)!=1
        a=next(iter(S)); il[w]=1+il[mulw(inv[a],wd[w])]
    print(nm,'order',N,'non-unique ancestors',bad,'distribution',sorted(Counter(il).items()),flush=True)
for a in (('A3',A3,24),('B3',B3,48),('H3',H3,120),('F4',F4,1152),('H4',H4,14400),('E6',E6,51840)): whole(*a)
# ---- Part 3
def lemmas(nm,M):
    n,R,ln,wd=group(M); N=len(R)
    mul=[[0]*N for _ in range(N)]
    for a in range(N):
        for b in range(N):
            x=a
            for i in wd[b]: x=R[x][i]
            mul[a][b]=x
    inv=[mul[a].index(0) for a in range(N)]
    refl={mul[mul[u][R[0][i]]][inv[u]] for u in range(N) for i in range(n)}
    le=[{w} for w in range(N)]   # le[w] = {u <= w}
    for w in range(N):           # BFS order: lengths nondecreasing
        for t in refl:
            u=mul[w][t]
            if ln[u]<ln[w]: le[w]|=le[u]
    c1=c2=c3=0
    D=[[0]*N for _ in range(N)]
    for y in range(N):
        for g in range(N):
            cand={mul[g][inv[z]] for z in le[y]}
            mn=[d for d in cand if all(d in le[e] for e in cand)]
            assert len(mn)==1; d=mn[0]; D[y][g]=d; z=mul[inv[d]][g]
            assert z in le[y] and ln[g]==ln[d]+ln[z]; c1+=1
            suf=[z for z in le[y] if ln[g]==ln[mul[g][inv[z]]]+ln[z]]
            assert z in suf and all(q in le[z] for q in suf); c3+=1
        for h in range(N):
            for g in le[h]: assert D[y][g] in le[D[y][h]]
    for v in range(N):
        for c in range(N):
            vc=mul[v][c]
            if ln[vc]==ln[v]+ln[c]:
                for u in le[v]: assert c in le[mul[inv[u]][vc]]; c2+=1
    for w in range(1,N):
        I=[u for u in range(N) if ln[w]==ln[u]+ln[mul[inv[u]][w]]==ln[u]+ln[mul[u][w]]]
        G=[u for u in I if all(x in le[u] for x in I)]
        assert len(G)==1 and G[0] and inv[G[0]]==G[0]
    print(nm,'lemmas ok: demazure',c1,'complementation',c2,'suffix max',c3,'step 4 for all w',flush=True)
lemmas('A3',A3); lemmas('B3',B3); lemmas('H3',H3)
