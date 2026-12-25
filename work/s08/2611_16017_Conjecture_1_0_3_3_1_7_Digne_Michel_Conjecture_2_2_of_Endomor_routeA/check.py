"""Exhaustive check of the reduction and of the connectivity claim in writeup.md.
For (W,S,delta,d): list all c with c.delta a good root of the full twist (tested in the
braid monoid by Garside normal forms, independently of the proof), pass to (z,tau,omega,m)
as in Section 2, and count classes under single steps by generators w0(I), I an omega-orbit
on S, each step being an honest conjugation of lifts.  The proof says: always 1 class."""
import sys, math, itertools
import numpy as np
sys.setrecursionlimit(10000)
def coxmat(n,edges):
    M=[[2]*n for _ in range(n)]
    for i in range(n): M[i][i]=1
    for (i,j,m) in edges: M[i][j]=M[j][i]=m
    return M
class Cox:
    def __init__(s,M):
        s.n=n=len(M); G=np.array([[-math.cos(math.pi/M[i][j]) for j in range(n)] for i in range(n)])
        key=lambda v:tuple(int(round(x*1e6)) for x in v)
        roots=[np.eye(n)[i] for i in range(n)]; idx={key(r):i for i,r in enumerate(roots)}
        q=0
        while q<len(roots):
            r=roots[q]; q+=1
            for i in range(n):
                t=r.copy(); t[i]-=2*(G[i]@r)
                if key(t) not in idx: idx[key(t)]=len(roots); roots.append(t)
        s.roots=roots; R=len(roots); s.pos=[min(r)>-1e-9 for r in roots]; s.N=sum(s.pos)
        s.gen=[]
        for i in range(n):
            p=[]
            for r in roots:
                t=r.copy(); t[i]-=2*(G[i]@r); p.append(idx[key(t)])
            s.gen.append(tuple(p))
        s.e=tuple(range(R)); s.key=key; s.idx=idx
        s.P=[i for i in range(R) if s.pos[i]]
        s.elts=[s.e]; seen={s.e}
        for w in s.elts:
            for g in s.gen:
                v=s.mul(w,g)
                if v not in seen: seen.add(v); s.elts.append(v)
        s.w0=max(s.elts,key=s.l)
        assert s.l(s.w0)==s.N
    def mul(s,a,b): return tuple([a[j] for j in b])   # a after b
    def inv(s,a):
        r=[0]*len(a)
        for i,x in enumerate(a): r[x]=i
        return tuple(r)
    def l(s,a): return sum(1 for i in s.P if not s.pos[a[i]])
    def aut(s,perm):  # permutation of simple roots -> permutation of roots
        return tuple(s.idx[s.key([r[perm.index(j)] for j in range(s.n)])] for r in s.roots)
    def act(s,t,w): return s.mul(s.mul(t,w),s.inv(t))
    def nf(s,fac):   # left-greedy normal form of a product of lifts
        fac=[f for f in fac if f!=s.e]; ch=True
        while ch:
            ch=False
            for k in range(len(fac)-1):
                a,b=fac[k],fac[k+1]; mv=True
                while mv:
                    mv=False
                    for g in s.gen:
                        gb=s.mul(g,b)
                        if s.l(gb)<s.l(b):
                            ag=s.mul(a,g)
                            if s.l(ag)>s.l(a): a,b=ag,gb; mv=ch=True
                fac[k],fac[k+1]=a,b
            fac=[f for f in fac if f!=s.e]
        return fac
def run(name,M,perm):
    W=Cox(M); dl=W.aut(list(perm)); N=W.N; out=[]
    for d in range(2,2*N+1):
        if (2*N)%d: continue
        L=2*N//d; good=[]
        dp=[W.e]
        for i in range(d): dp.append(W.mul(dl,dp[-1]))
        for c in W.elts:
            if W.l(c)!=L: continue
            u=W.e; ok=True
            for i in range(1,d//2+1):       # u.delta^i=(c delta)^i
                u=W.mul(u,W.act(dp[i-1],c))
                if W.l(u)!=i*L: ok=False;break
            if ok and W.nf([W.act(dp[i],c) for i in range(d)])==[W.w0,W.w0]: good.append(c)
        if not good: continue
        eta=tuple(W.idx[W.key(-W.roots[W.w0[i]])] for i in range(len(W.roots)))
        if d%2==0:
            m=d//2; tau=dl; om=W.mul(eta,dp[m]); Y={c:c for c in good}
        else:
            m=d;p=d//2; om=dp[d]; tau=W.mul(W.inv(dp[p]),eta); Y={}
            for c in good:
                u=W.e
                for i in range(p): u=W.mul(u,W.act(dp[i],c))
                z=W.act(W.inv(dp[p]),W.mul(W.inv(u),W.w0)); Y[z]=c
                assert W.l(W.mul(z,W.act(tau,z)))==2*W.l(z) and W.mul(z,W.act(tau,z))==c
        assert len(Y)==len(good)
        for z in Y:
            assert W.act(om,z)==z; u=W.e; t=W.e
            for i in range(m): u=W.mul(u,W.act(t,z)); t=W.mul(tau,t)
            assert u==W.w0 and W.l(z)*m==N
        # generators of W^omega
        gens=[];left=set(range(W.n))
        while left:
            i=min(left);O=[];j=i
            while j not in O: O.append(j); j=om[j]
            left-=set(O); g=W.e; ch=True
            while ch:
                ch=False
                for j in O:
                    h=W.mul(g,W.gen[j])
                    if W.l(h)>W.l(g): g=h;ch=True
            gens.append(g)
        todo=set(Y);cl=0
        while todo:
            cl+=1;st=[todo.pop()]
            while st:
                z=st.pop();lz=W.l(z)
                for g in gens:
                    lg=W.l(g);tg=W.act(tau,g)
                    a=W.mul(g,z);b=W.mul(z,tg)
                    if W.l(a)==lz-lg and W.l(W.mul(a,tg))==lz: r=W.mul(a,tg)
                    elif W.l(b)==lz-lg and W.l(W.mul(g,b))==lz: r=W.mul(g,b)
                    else: continue
                    assert r in Y, "step leaves the set"
                    if r in todo: todo.remove(r);st.append(r)
        out.append((d,len(good),cl))
        if cl!=1: print("!!!!",name,d,len(good),cl)
    print(name,"|W|=%d"%len(W.elts),"(d,#good,classes):",out,flush=True)
A=lambda n:[(i,i+1,3) for i in range(n-1)]
def prod(E,n,k): return [(i+n*r,j+n*r,m) for r in range(k) for i,j,m in E]
def cyc(n,k): return [ (i+n)%(n*k) for i in range(n*k)]
T=[]
for n in range(1,6): T.append(("A%d"%n,coxmat(n,A(n)),range(n)))
for n in range(2,7): T.append(("2A%d"%n,coxmat(n,A(n)),range(n)[::-1]))
for n in (2,3,4): T.append(("B%d"%n,coxmat(n,A(n-1)+[(n-2,n-1,4)]),range(n)))
for m in (4,5,6,7,8): T.append(("2I2(%d)"%m,coxmat(2,[(0,1,m)]),(1,0)))
D=lambda n:A(n-1)+[(n-3,n-1,3)]
T+=[("D4",coxmat(4,D(4)),range(4)),("2D4",coxmat(4,D(4)),(0,1,3,2)),("3D4",coxmat(4,D(4)),(2,1,3,0)),
 ("D5",coxmat(5,D(5)),range(5)),("2D5",coxmat(5,D(5)),(0,1,2,4,3)),
 ("H3",coxmat(3,[(0,1,5),(1,2,3)]),range(3)),("F4",coxmat(4,[(0,1,3),(1,2,4),(2,3,3)]),range(4)),
 ("2F4",coxmat(4,[(0,1,3),(1,2,4),(2,3,3)]),(3,2,1,0)),
 ("A1^2 swap",coxmat(2,[]),(1,0)),("A1^4 cyc",coxmat(4,[]),cyc(1,4)),("A2^2 swap",coxmat(4,prod(A(2),2,2)),cyc(2,2)),
 ("A2^2 swap.2",coxmat(4,prod(A(2),2,2)),(2,3,1,0)),("A2^3 cyc",coxmat(6,prod(A(2),2,3)),cyc(2,3)),
 ("A3^2 swap",coxmat(6,prod(A(3),3,2)),cyc(3,2)),("A3^2 swap.2",coxmat(6,prod(A(3),3,2)),(3,4,5,2,1,0)),
 ("A1xA2 (flip)",coxmat(3,[(1,2,3)]),(0,2,1)),
 ("2D6",coxmat(6,D(6)),(0,1,2,3,5,4))]
E6=[(0,2,3),(2,3,3),(3,4,3),(4,5,3),(1,3,3)]
if len(sys.argv)>1: T=[("2E6",coxmat(6,E6),(5,1,4,3,2,0)),("H4",coxmat(4,[(0,1,5),(1,2,3),(2,3,3)]),range(4))]
for n,M,p in T: run(n,M,list(p))
