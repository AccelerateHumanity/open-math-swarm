"""Exact check of Conjecture 7.15 (1),(2) for a Coxeter type (needed for H3, H4).
Arithmetic in Z[phi], phi^2=phi+1; m=4 uses an integral Cartan matrix. No floating point.
Camb(c) = c-sortable elements with weak order (inclusion of inversion sets).
For every orientation and every base point x: the flip-equivalent order with least element x is
a lattice, all joins of two covers and meets of two cocovers span polygons, chains (2,m) at EVERY element;
atoms and coatoms are matched by AC-correspondences."""
import sys, itertools
from collections import Counter
def cox(t):
    n=int(t[1:]); E={(i,i+1):3 for i in range(n-1)}
    if t[0]=='D': E={(i,i+1):3 for i in range(n-2)}; E[(n-3,n-1)]=3
    if t[0]=='B': E[(0,1)]=4
    if t[0]=='H': E[(0,1)]=5
    if t[0]=='F': E[(1,2)]=4
    return n,E
def mul(a,b): return (a[0]*b[0]+a[1]*b[1], a[0]*b[1]+a[1]*b[0]+a[1]*b[1])
def roots(t):
    n,E=cox(t)
    A=[[(2,0) if i==j else (0,0) for j in range(n)] for i in range(n)]
    for (i,j),m in E.items():
        A[i][j]=A[j][i]={3:(-1,0),4:(-1,0),5:(0,-1)}[m]
        if m==4: A[j][i]=(-2,0)
    def s(i,v):
        p=(0,0)
        for j in range(n):
            q=mul(A[i][j],v[j]); p=(p[0]+q[0],p[1]+q[1])
        w=list(v); w[i]=(v[i][0]-p[0],v[i][1]-p[1]); return tuple(w)
    simp=[tuple((1,0) if j==i else (0,0) for j in range(n)) for i in range(n)]
    pos=list(simp); idx={v:k for k,v in enumerate(pos)}; k=0
    while k<len(pos):
        for i in range(n):
            if pos[k]!=simp[i]:
                w=s(i,pos[k])
                if w not in idx: idx[w]=len(pos); pos.append(w)
        k+=1
    N=len(pos)            # root k positive, k+N its negative
    act=[[N+i if k==i else idx[s(i,pos[k])] for k in range(N)] for i in range(n)]
    act=[a+[(x+N)%(2*N) for x in a] for a in act]
    return n,E,N,act
def sortable(R,c):
    n,E,N,act=R; out=set()
    def rec(w,inv,K):           # w = permutation of roots, K = last block (in the order of c)
        out.add(inv)
        for b in range(1,1<<len(K)):
            Kp=[K[i] for i in range(len(K)) if b>>i&1]; ww=w; ii=inv
            for s in Kp:
                r=ww[s]
                if r>=N: break   # word not reduced
                ii|=1<<r; ww=[ww[x] for x in act[s]]
            else: rec(ww,ii,Kp)
    rec(list(range(2*N)),0,list(c)); return sorted(out,key=lambda s:(bin(s).count('1'),s))
def hasse(E):
    N=len(E); cov=[]
    for i in range(N):
        ups=[j for j in range(i+1,N) if E[i]&~E[j]==0]
        mins=[]
        for j in ups:
            if all(E[k]&~E[j] for k in mins): mins.append(j)
        cov+=[(i,j) for j in mins]
    return N,cov
def closure(N,out):
    U=[None]*N
    def go(a):
        if U[a] is None:
            r=1<<a
            for b in out[a]: r|=go(b)
            U[a]=r
        return U[a]
    for a in range(N): go(a)
    return U
def adj(N,cov):
    o=[[] for _ in range(N)]; i=[[] for _ in range(N)]
    for a,b in cov: o[a].append(b); i[b].append(a)
    return o,i
def check(N,cov,n,cnt):
    o,i=adj(N,cov); U=closure(N,o); Dn=closure(N,i)
    assert all(len(o[a])+len(i[a])==n for a in range(N))      # n-regular
    iu={u:a for a,u in enumerate(U)}; idn={u:a for a,u in enumerate(Dn)}
    assert len(iu)==N and (1<<N)-1 in iu and (1<<N)-1 in idn
    for a in range(N):
        for b in range(a): assert (U[a]&U[b]) in iu and (Dn[a]&Dn[b]) in idn   # lattice
    bot=[a for a in range(N) if not i[a]][0]; top=[a for a in range(N) if not o[a]][0]; full=(1<<N)-1
    ac={(a,b) for a in o[bot] for b in i[top] if U[a]^Dn[b]==full}          # AC-correspondences
    assert len(ac)==n==len({a for a,_ in ac})==len({b for _,b in ac})
    def poly(x,y,nx,I):  # both chains x->y are disjoint inside I and exhaust it
        L=[];S=set()
        st=[w for w in nx[x] if I>>w&1]; assert len(st)==2
        for s in st:
            l=1
            while s!=y:
                assert s not in S; S.add(s)
                q=[w for w in nx[s] if I>>w&1]; assert len(q)==1
                s=q[0]; l+=1
            L.append(l)
        assert len(S)+2==bin(I).count('1'); return tuple(sorted(L))
    for x in range(N):
        for a,b in itertools.combinations(o[x],2):
            y=iu[U[a]&U[b]]; L=poly(x,y,o,U[x]&Dn[y]); assert L[0]==2; cnt[L]+=1
        for a,b in itertools.combinations(i[x],2):
            y=idn[Dn[a]&Dn[b]]; L=poly(x,y,i,Dn[x]&U[y]); assert L[0]==2
if __name__=="__main__":
    for t in sys.argv[1:]:
        R=roots(t); n,E=R[0],R[1]; seen=set()
        for c in itertools.permutations(range(n)):
            k=tuple(c.index(a)<c.index(b) for a,b in E)
            if k in seen: continue
            seen.add(k); N,cov=hasse(sortable(R,c)); cnt=Counter()
            res={0:cov}; q=[0]
            for x in q:
                o,_=adj(N,res[x]); U=closure(N,o); assert U[x]==(1<<N)-1
                check(N,res[x],n,cnt)
                for a in o[x]:
                    if a not in res:
                        B=U[a]; res[a]=[(v,u) if (B>>v&1) and not B>>u&1 else (u,v) for u,v in res[x]]; q.append(a)
            assert len(res)==N
            print(t,"c =",c,"positive roots",R[2],"elements",N,"base points checked",len(res),"polygons",dict(cnt),flush=True)
        print(t,"OK,",len(seen),"orientations",flush=True)
