"""Numerical test of every step of writeup.md.  Laurent polynomials in v are dicts exponent->int.
Conventions of arXiv:2607.00426 at q=1.  Weights are written in fundamental-weight coordinates."""
import sys, itertools, random
from collections import defaultdict
import sympy as sp
C={'A2':[[2,-1],[-1,2]],'B2':[[2,-2],[-1,2]],'G2':[[2,-1],[-3,2]],
   'B3':[[2,-1,0],[-1,2,-2],[0,-1,2]],'C3':[[2,-1,0],[-1,2,-1],[0,-2,2]]}
# convention C[i][j]=<alpha_i,alpha_j^vee>: row i = alpha_i in fundamental weights
def setup(t):
    c=C[t];n=len(c)
    al=[tuple(r) for r in c]                       # simple roots
    # pairs (root, coroot): root in weight coords, coroot as functional on weights (coeffs in simple coroots)
    prs={(al[i],tuple(int(i==j) for j in range(n))) for i in range(n)}
    while True:
        new=set(prs)
        for (r,cr) in prs:
            for i in range(n):
                k=r[i]; r2=tuple(a-k*b for a,b in zip(r,al[i]))
                m=sum(cr[j]*al[i][j] for j in range(n)); cr2=list(cr); cr2[i]-=m
                new.add((r2,tuple(cr2)))
        if new==prs: break
        prs=new
    inv=sp.Matrix(c).inv()
    ht=lambda r: sum(sp.Matrix([r])*inv)
    pos=[p for p in prs if all(x>=0 for x in p[1])]
    hi=max(pos,key=lambda p:ht(p[0]))
    simple=[(al[i],tuple(int(i==j) for j in range(n))) for i in range(n)]
    s0=(tuple(-x for x in hi[0]),tuple(-x for x in hi[1]))
    return n,simple+[s0],pos,hi          # generator index n is s_0
class W:
    """affine Weyl group: element = (images of fundamental weights, translation) acting faithfully on X+Z delta"""
    def __init__(s,t):
        s.n,s.gen,s.pos,s.hi=setup(t); n=s.n
        # affine matrix on X+Z delta: s_i(l)=l-<l,cr_i> (r_i + d_i delta), d_0=1
        s.mats=[]
        for g,(r,cr) in enumerate(s.gen):
            d=int(g==n)
            m=[[int(i==j)-cr[i]*(tuple(r)+(d,))[j] for j in range(n+1)] for i in range(n)]
            m.append([0]*n+[1]); s.mats.append(tuple(map(tuple,m)))
        s.e=tuple(tuple(int(i==j) for j in range(n+1)) for i in range(n+1))
        s.len={s.e:0}; s.word={s.e:()}; s.levels=[[s.e]]
        s.memo={}
    def mul(s,a,b):   # product a*b acting on row vectors on the right: (l)(ab) = a(b(l))
        return tuple(tuple(sum(b[i][k]*a[k][j] for k in range(s.n+1)) for j in range(s.n+1)) for i in range(s.n+1))
    def grow(s,L):
        while len(s.levels)<=L:
            nx=[]
            for x in s.levels[-1]:
                for g in range(s.n+1):
                    y=s.mul(x,s.mats[g])
                    if y not in s.len:
                        s.len[y]=len(s.levels); s.word[y]=s.word[x]+(g,); nx.append(y)
            s.levels.append(nx)
    def minrep(s,x):  # minimal in W_fin x
        return all(s.length(s.mul(s.mats[g],x))>s.len[x] for g in range(s.n))
    def length(s,x):
        s_=s.len.get(x)
        return s_ if s_ is not None else 10**9
def add(d,k,p,sh=1):
    q=d.setdefault(k,{})
    for e,c in p.items():
        q[e]=q.get(e,0)+sh*c
        if not q[e]: del q[e]
    if not q: del d[k]
H1={-1:-1,1:1}   # hbar=v-v^-1
def pm(p,q):
    r=defaultdict(int)
    for a,b in p.items():
        for c,d in q.items(): r[a+c]+=b*d
    return {k:v for k,v in r.items() if v}
def rmul(w,h,g):  # h*H_g ; H_s^2 = 1-hbar H_s
    out={}
    for x,p in h.items():
        y=w.mul(x,w.mats[g])
        add(out,y,p)
        if w.length(y)<w.len[x]: add(out,x,pm(p,H1),-1)
    return out
def phi(w,x,l):   # phi(H_x X^l)
    if x==w.e: return {x:{0:1}}
    if not any(l): return {x:{0:1}}
    key=(x,l)
    if key in w.memo: return w.memo[key]
    g=w.word[x][-1]; xp=w.mul(x,w.mats[g]); r,cr=w.gen[g]
    k=sum(a*b for a,b in zip(l,cr))
    out=rmul(w,phi(w,xp,tuple(a-k*b for a,b in zip(l,r))),g)
    if k>0: tm=[(1,-j) for j in range(1,k+1)]
    else: tm=[(-1,j) for j in range(0,-k)]
    for sg,j in tm:
        for y,p in phi(w,xp,tuple(a+j*b for a,b in zip(l,r))).items(): add(out,y,pm(p,H1),sg)
    w.memo[key]=out
    return out
def divh(p):  # divide by hbar exactly
    p=dict(p);r={}
    while p:
        e=max(p);c=p[e];r[e-1]=c
        for a,b in ((e,c),(e-2,-c)):
            p[a]=p.get(a,0)-b
            if not p[a]: del p[a]
        assert len(r)<200
    return r
def d_op(w,x,i):
    l=tuple(int(i==j) for j in range(w.n)); o={k:dict(p) for k,p in phi(w,x,l).items()}
    add(o,x,{0:-1}); return {y:divh(p) for y,p in o.items()}
# fields
class Fp:
    def __init__(s,p): s.p=p
    def fi(s,n): return n%s.p
    def add(s,a,b): return (a+b)%s.p
    def neg(s,a): return -a%s.p
    def mul(s,a,b): return a*b%s.p
    def inv(s,a): return pow(a,-1,s.p)
class F4:   # 0,1,2=w,3=w+1
    M=[[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]]
    def fi(s,n): return n%2
    def add(s,a,b): return a^b
    def neg(s,a): return a
    def mul(s,a,b): return s.M[a][b]
    def inv(s,a): return [0,1,3,2][a]
def ev(F,p,v):
    r=0;vi=F.inv(v)
    for e,c in p.items():
        t=F.fi(c)
        for _ in range(abs(e)): t=F.mul(t,v if e>0 else vi)
        r=F.add(r,t)
    return r
def solve(w,L,F,v):
    """dim of ker of all d_i on span{H_x: l(x)<=L}, and rank of its projection to W^+"""
    xs=[x for lv in w.levels[:L+1] for x in lv]
    # order columns: non-minimal first => pivots there; free columns are read off as W^+ iff conjecture holds in this window
    cols=sorted(xs,key=lambda x:(w.plus[x],w.len[x])); idx={x:i for i,x in enumerate(cols)}
    rows=defaultdict(dict)
    for x in xs:
        for i in range(w.n):
            for y,p in w.d[x,i].items():
                c=ev(F,p,v)
                if c: rows[y,i][idx[x]]=c
    piv={}
    for r in rows.values():
        r=dict(r)
        while r:
            c=min(r)
            if c in piv:
                q=piv[c];m=F.neg(r[c])
                for k,z in q.items():
                    t=F.add(r.get(k,0),F.mul(m,z))
                    if t: r[k]=t
                    else: r.pop(k,None)
            else:
                iv=F.inv(r[c]); piv[c]={k:F.mul(iv,z) for k,z in r.items()}; break
    nonmin=sum(1 for x in cols if not w.plus[x])
    free=len(cols)-len(piv)
    bad=sum(1 for c in range(nonmin) if c not in piv)   # nonzero => projection to W^+ not injective
    return len(cols),len(cols)-nonmin,free,bad
def steinberg(t):
    n,gen,pos,hi=setup(t)
    refl=[]
    for (r,cr) in gen[:n]:
        refl.append(lambda l,r=r,cr=cr: tuple(a-sum(x*y for x,y in zip(l,cr))*b for a,b in zip(l,r)))
    I=[tuple(int(i==j) for j in range(n)) for i in range(n)]
    ap=lambda m,l: tuple(sum(l[i]*m[i][j] for i in range(n)) for j in range(n))
    G={tuple(I)};fr=[tuple(I)]
    while fr:
        nf=[]
        for m in fr:
            for s in refl:
                q=tuple(s(b) for b in m)
                if q not in G: G.add(q);nf.append(q)
        fr=nf
    G=sorted(G)
    invG={}
    for g in G:
        for h in G:
            if all(ap(g,ap(h,b))==b for b in I): invG[g]=h
    posr={p[0] for p in pos}
    ew=[]
    for g in G:
        lam=[int(ap(invG[g],gen[i][0]) not in posr) for i in range(n)]
        ew.append(ap(invG[g],tuple(lam)))
    p=1000003; rnd=random.Random(1)
    for _ in range(3):
        # evaluate at X^{om_i}=x_i, x_i=square root y_i^2 to have half weights
        y=[rnd.randrange(2,p) for _ in range(n)]
        mon=lambda l: __import__('math').prod(pow(a,b%(p-1),p) for a,b in zip(y,l))%p
        M=[[mon(tuple(2*x for x in ap(u,l))) for l in ew] for u in G]
        det=1
        N=len(G)
        for c in range(N):
            pr=next((r for r in range(c,N) if M[r][c]),None)
            if pr is None: det=0;break
            if pr!=c: M[c],M[pr]=M[pr],M[c];det=-det
            det=det*M[c][c]%p;iv=pow(M[c][c],-1,p)
            for r in range(c+1,N):
                f=M[r][c]*iv%p
                if f: M[r]=[(a-f*b)%p for a,b in zip(M[r],M[c])]
        rhs=1
        for r in posr: rhs=rhs*pow(mon(r)-mon(tuple(-x for x in r)),N//2,p)%p
        assert det%p in (rhs,-rhs%p),(t,det,rhs)
    print(t,'Steinberg determinant ok, |W|=',len(G),flush=True)
def nilpotent(w,Nn):
    """products of N operators d land in B (= killed by one more), generic elements"""
    rnd=random.Random(2)
    for x in rnd.sample(w.levels[-1],min(4,len(w.levels[-1]))):
        h={x:{0:1}}
        def ap(h,i):
            o={}
            for y,p in h.items():
                for z,q in w.d[y,i].items(): add(o,z,pm(p,q))
            return o
        for _ in range(Nn): h=ap(h,rnd.randrange(w.n))
        assert all(not ap(h,i) for i in range(w.n))
    print('  N-fold products of the d_i land in B: ok',flush=True)
if __name__=='__main__':
    for t,L in [a.split(':') for a in sys.argv[1:]]:
        L=int(L); steinberg(t)
        w=W(t); w.grow(L+1)
        w.plus={x:w.minrep(x) for lv in w.levels[:L+1] for x in lv}
        w.levels=w.levels[:L+1]
        w.d={(x,i):d_op(w,x,i) for x in w.plus for i in range(w.n)}
        cs=w.hi[1]; b={w.mats[w.n]:1}
        for i in range(w.n): b[w.mats[i]]=cs[i]
        for i in range(w.n):
            o={}
            for x,c in b.items():
                for y,p in w.d[x,i].items(): add(o,y,p,c)
            assert not o
        print(t,'B_{s0} of Lemma 2.5 lies in B: ok')
        if len(w.pos)<=L: nilpotent(w,len(w.pos))
        P=1000003
        for nm,F,v in [('generic v',Fp(P),12345),('v=1',Fp(P),1),('v=-1',Fp(P),P-1),('F_4,v=omega',F4(),2),('F_5,v=2',Fp(5),2),('F_7,v=3',Fp(7),3),('F_2,v=1 (not needed)',Fp(2),1),('F_3,v=1 (not needed)',Fp(3),1)]:
            res=[solve(w,l,F,v) for l in range(L+1)]
            ok=all(a[2]==a[1] and a[3]==0 for a in res)
            print('  %-22s'%nm,'OK' if ok else 'FAILS','(l,#W,#W+,dim B,non-inj)=',(L,)+res[-1],flush=True)
