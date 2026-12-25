"""Exact weight-two (Griess) algebra of W^k(g,s), s even with zero centralizer, in the Miura image in V(g_0).
W_2 = { (1/2):Q_v: + beta_v(-2) : v in g^f_{-1} },  Q_v(q)=([v,N q]|q), N=(ad f: g_1->g_0)^{-1}, beta_v fixed by L_1=0."""
import sys
from fractions import Fraction as F
from math import sqrt
def mm(A,B):
    n=len(A);R=[[F(0)]*n for _ in range(n)]
    for i in range(n):
        for k in range(n):
            a=A[i][k]
            if a:
                Bk=B[k]
                for j in range(n):
                    if Bk[j]: R[i][j]+=a*Bk[j]
    return R
def sub(A,B): return [[a-b for a,b in zip(r,s)] for r,s in zip(A,B)]
def add(A,B,c=1): return [[a+c*b for a,b in zip(r,s)] for r,s in zip(A,B)]
def br(A,B): return sub(mm(A,B),mm(B,A))
def trp(A,B): n=len(A); return F(0)+sum(A[i][j]*B[j][i] for i in range(n) for j in range(n) if A[i][j])
def flat(A): return [F(a) for r in A for a in r]
def rref(M):
    M=[r[:] for r in M];p=[];r=0
    if not M: return M,p
    for c in range(len(M[0])):
        q=next((i for i in range(r,len(M)) if M[i][c]!=0),None)
        if q is None: continue
        M[r],M[q]=M[q],M[r];iv=1/F(M[r][c]);M[r]=[x*iv for x in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]!=0:
                t=M[i][c];M[i]=[x-t*y for x,y in zip(M[i],M[r])]
        p.append(c);r+=1
        if r==len(M):break
    return M,p
def null(M,n):
    R,p=rref(M);fr=[c for c in range(n) if c not in p];o=[]
    for c in fr:
        v=[F(0)]*n;v[c]=F(1)
        for i,q in enumerate(p): v[q]=-R[i][c]
        o.append(v)
    return o
def solve(cols,b):   # coefficients of b in columns (list of vectors)
    M=[[c[i] for c in cols]+[b[i]] for i in range(len(b))]
    R,p=rref(M)
    if len(cols) in p: return None
    s=[F(0)]*len(cols)
    for i,q in enumerate(p): s[q]=R[i][-1]
    return s
def inv(M):
    n=len(M);R,p=rref([list(map(F,M[i]))+[F(int(i==j)) for j in range(n)] for i in range(n)]);return [r[n:] for r in R]

def classical(typ,la):
    """so/sp with f a sum of Jordan blocks; form J with J(v_i,v_{a-1-i})=(-1)^i"""
    n=sum(la);x=[];f=[[0]*n for _ in range(n)];J=[[0]*n for _ in range(n)];o=0
    for a in la:
        for i in range(a):
            x.append(F(a-1,2)-i);J[o+i][o+a-1-i]=(-1)**i
            if i<a-1:f[o+i+1][o+i]=1
        o+=a
    Jt=[list(r) for r in zip(*J)];s=1 if typ!='C' else -1
    assert Jt==[[s*y for y in r] for r in J]
    # X in g iff X^T J + J X = 0 ; X=J^{-1}S, S antisym (so) / sym (sp)
    Ji=inv(J);bas=[]
    for i in range(n):
        for j in range(i,n):
            if s==1 and i==j: continue
            S=[[0]*n for _ in range(n)];S[i][j]=1;S[j][i]=1 if s==-1 else -1
            if i==j:S[i][i]=1
            bas.append(mm(Ji,S))
    return bas,x,f,(F(1) if typ=='C' else F(1,2))
def g2(sigma=F(1)):
    def E(l):
        M=[[0]*7 for _ in range(7)]
        for i,j,c in l:M[i-1][j-1]=c
        return M
    e1=E([(1,2,1),(3,4,2),(4,5,1),(6,7,1)]);f1=E([(2,1,1),(4,3,1),(5,4,2),(7,6,1)])
    e2=E([(2,3,1),(5,6,1)]);f2=E([(3,2,1),(6,5,1)])
    B=[e1,f1,e2,f2];i=0
    while True:
        new=False
        for a in list(B):
            for b in (e1,f1,e2,f2):
                c=br(a,b)
                if solve([flat(y) for y in B],flat(c)) is None:B.append(c);new=True
        if not new:break
    assert len(B)==14
    # x: alpha_1 (short)=0, alpha_2=1 : diag weights
    x=[F(1),F(1),F(0),F(0),F(0),F(-1),F(-1)]
    y=f2
    for _ in range(3): y=br(f1,y)
    return B,x,add(f2,y,sigma),F(1,2)
class W2:
    def __init__(s,data):
        bas,x,f,nf=data;n=len(x);s.nf=nf
        X=[[x[i] if i==j else F(0) for j in range(n)] for i in range(n)]
        def piece(m):
            # grade-m part of span(bas)
            if all(len({x[i]-x[j] for i in range(n) for j in range(n) if b[i][j]})==1 for b in bas):
                return [b for b in bas if next(x[i]-x[j] for i in range(n) for j in range(n) if b[i][j])==m]
            out=[]
            for b in bas:
                c=[[b[i][j] if x[i]-x[j]==m else F(0) for j in range(n)] for i in range(n)]
                if any(map(any,c)) and solve([flat(z) for z in out],flat(c)) is None if out else any(map(any,c)): out.append(c)
            return out
        g0,g1,gm=piece(0),piece(1),piece(-1)
        d=len(g0);assert len(g1)==d==len(gm);s.d=d;s.g0=g0
        # sparse coordinates through dual basis for the form
        frm=lambda A,B:nf*trp(A,B)
        G=[[frm(a,b) for b in g0] for a in g0];Gi=inv(G);s.G=G;s.Gi=Gi
        co=lambda A:[sum(Gi[i][j]*c[j] for j in range(d)) for c in [[frm(A,b) for b in g0]] for i in range(d)]
        s.co=co
        s.C=[[co(br(a,b)) for b in g0] for a in g0]
        kil=[[sum(s.C[a][i][j]*s.C[b][j][i] for i in range(d) for j in range(d) if s.C[a][i][j]) for b in range(d)] for a in range(d)]
        s.kil=kil
        A=[co(br(f,u)) for u in g1]      # rows: ad f u_i in g0 coords
        N=inv([list(r) for r in zip(*A)]) # N[i][j]: coefficient of u_i in N b_j
        cols=[flat(br(f,v)) for v in gm]
        K=null([list(r) for r in zip(*cols)],len(gm))
        s.vs=[]
        def comb(c,B):
            R=[[F(0)]*n for _ in range(n)]
            for t,b in zip(c,B):
                if t:R=add(R,b,t)
            return R
        fc=solve([flat(v) for v in gm],flat(f));K=[fc]+[v for v in K]
        # independent
        keep=[]
        for v in K:
            if not keep or solve(keep,v) is None: keep.append(v)
        s.vm=len(keep)
        Nb=[comb([N[i][j] for i in range(d)],g1) for j in range(d)]
        s.Q=[]
        for v in keep:
            V=comb(v,gm)
            low=[[frm(br(V,Nb[i]),g0[j]) for j in range(d)] for i in range(d)]
            low=[[(low[i][j]+low[j][i])/2 for j in range(d)] for i in range(d)]
            up=mmr(mmr(Gi,low),Gi);s.Q.append(up)
        s.x=co(X)
        # 2rho_{>0} on g0 : trace on g_{>0}
        tot=[F(0)]*d;m=1
        while piece(m):
            P=piece(m)
            PF=[flat(p) for p in P]
            for i,b in enumerate(g0):
                for j,p in enumerate(P):
                    tot[i]+=solve(PF,flat(br(b,p)))[j] if d<=12 else 0
            m+=1
        s.tot=tot
        s.rho=[sum(Gi[i][j]*tot[j] for j in range(d))/2 for i in range(d)]
    def run(s,kap):
        d=s.d
        lev=[[kap*s.G[i][j]-F(s.kil[i][j])/2 for j in range(d)] for i in range(d)]
        s.lev=lev
        def act(i,m,v):
            o={}
            for w,c in v.items():
                if m<0:
                    k=((m,i),)+w;o[k]=o.get(k,0)+c;continue
                # commute through
                pre=()
                for t,(n,j) in enumerate(w):
                    rest=w[t+1:]
                    if m+n==0 and m: 
                        k=pre+rest;o[k]=o.get(k,0)+c*m*lev[i][j]
                    C=s.C[i][j]
                    for l in range(d):
                        if C[l]:
                            if m+n<0:
                                k=pre+((m+n,l),)+rest;o[k]=o.get(k,0)+c*C[l]
                            else:
                                for w2,c2 in act(l,m+n,{rest:c*C[l]}).items():
                                    k=pre+w2;o[k]=o.get(k,0)+c2
                    pre=pre+((n,j),)
            return {k:c for k,c in o.items() if c}
        def norm(v):
            Q=[[F(0)]*d for _ in range(d)];l=[F(0)]*d;c0=F(0)
            for w,c in v.items():
                if w==():c0+=c
                elif len(w)==1:
                    l[w[0][1]]+=c
                else:
                    a,b=w[0][1],w[1][1];Q[a][b]+=c/2;Q[b][a]+=c/2
                    for t in range(d): l[t]+=c*s.C[a][b][t]/2   # ab=(ab+ba)/2+[a,b](-2)/2
            return Q,l,c0
        def prod(X,n,Y):
            Q,be=X;o={}
            YV={}
            for a in range(d):
                for b in range(d):
                    if Y[0][a][b]:YV[((-1,a),(-1,b))]=Y[0][a][b]
                if Y[1][a]:YV[((-2,a),)]=Y[1][a]
            def ac(v,c):
                for k,z in v.items():o[k]=o.get(k,0)+c*z
            cache={}
            def A(i,m):
                if (i,m) not in cache:cache[i,m]=act(i,m,YV)
                return cache[i,m]
            for a in range(d):
                if n and be[a]: ac(A(a,n-1),-n*be[a])
                for j in range(0,3):
                    # sum_b Q[a][b]: b(n+j)Y combined first
                    if n+j<=2:
                        v={}
                        for b in range(d):
                            if Q[a][b]:
                                for k,z in A(b,n+j).items():v[k]=v.get(k,0)+Q[a][b]*z
                        ac(act(a,-1-j,v),1)
                    if j<=2:
                        v={}
                        for b in range(d):
                            if Q[b][a]:
                                for k,z in A(b,j).items():v[k]=v.get(k,0)+Q[b][a]*z
                        ac(act(a,n-1-j,v),1)
            return norm({k:z for k,z in o.items() if z})
        h=F(1,2)
        # L (for v=f): (1/2 kap) Cas + (x - rho/kap)(-2)
        Lq=[[t/(2*kap) for t in r] for r in s.Gi];Lb=[s.x[i]-s.rho[i]/kap for i in range(d)]
        L=(Lq,Lb)
        el=[]
        for Q in s.Q:
            q=[[t*h for t in r] for r in Q]
            _,l,_=prod(L,2,(q,[F(0)]*d))
            # L_(2) b(-2) = 2b + (from x-part) constant; so beta=-l/2
            el.append((q,[-t/2 for t in l]))
        for e in el: 
            z=prod(L,2,e);assert not any(z[1]) and z[2]==0
        s.el=el;s.act=act;s.norm=norm
        fl=lambda e:[t for r in e[0] for t in r]+list(e[1])
        B=[fl(e) for e in el];m=len(el)
        S=[[None]*m for _ in range(m)]
        for i in range(m):
            for j in range(i,m):
                z=prod(el[i],1,el[j]);c=solve(B,fl(z))
                if c is None: raise Exception("NOT CLOSED")
                S[i][j]=S[j][i]=c
        Bf=[[prod(el[i],3,el[j])[2] for j in range(m)] for i in range(m)]
        return S,Bf,el,L
def mmr(A,B): return [[sum(a*b for a,b in zip(r,c) if a and b) for c in zip(*B)] for r in A]
def invariant(S,B):
    m=len(B);Bi=inv(B)
    C=[[[sum(S[i][j][l]*B[l][k] for l in range(m)) for k in range(m)] for j in range(m)] for i in range(m)]
    # full contraction sum C_ijk C^ijk
    t=F(0)
    U=[[[sum(Bi[a][i]*C[i][j][k] for i in range(m)) for k in range(m)] for j in range(m)] for a in range(m)]
    U=[[[sum(Bi[b][j]*U[a][j][k] for j in range(m)) for k in range(m)] for b in range(m)] for a in range(m)]
    U=[[[sum(Bi[c][k]*U[a][b][k] for k in range(m)) for c in range(m)] for b in range(m)] for a in range(m)]
    return sum(U[a][b][c]*C[a][b][c] for a in range(m) for b in range(m) for c in range(m))

def modes(w,X,n,v,wt):
    """X_(n) v for X=(Q,beta) of weight two, v a dict state of weight wt in V(g_0) (after w.run)."""
    Q,be=X;d=w.d;o={}
    def ac(z,c):
        for k,t in z.items():
            o[k]=o.get(k,0)+c*t
    cache={}
    def A(i,m):
        if (i,m) not in cache: cache[i,m]=w.act(i,m,v)
        return cache[i,m]
    def lin(col,m):
        r={}
        for b in range(d):
            if col[b]:
                for k,t in A(b,m).items(): r[k]=r.get(k,0)+col[b]*t
        return r
    for a in range(d):
        if n and be[a]: ac(A(a,n-1),-n*be[a])
        for j in range(0,max(wt,wt-n)+1):
            if n+j<=wt: ac(w.act(a,-1-j,lin(Q[a],n+j)),1)
            if j<=wt: ac(w.act(a,n-1-j,lin([Q[b][a] for b in range(d)],j)),1)
    return {k:t for k,t in o.items() if t}
def state(X):
    Q,be=X;d=len(be);o={}
    for a in range(d):
        for b in range(d):
            if Q[a][b]: o[((-1,a),(-1,b))]=Q[a][b]
        if be[a]: o[((-2,a),)]=be[a]
    return o
def lc(*p):
    o={}
    for c,v in p:
        for k,t in v.items(): o[k]=o.get(k,0)+c*t
    return {k:t for k,t in o.items() if t}
_nf={}
def _canon(w,word):
    key=(id(w),word)
    if key in _nf: return _nf[key]
    for t in range(len(word)-1):
        if word[t]>word[t+1]:
            (m,i),(n,j)=word[t],word[t+1]
            o=dict(_canon(w,word[:t]+(word[t+1],word[t])+word[t+2:]))
            for l in range(w.d):
                c=w.C[i][j][l]
                if c:
                    for k,z in _canon(w,word[:t]+((m+n,l),)+word[t+2:]).items(): o[k]=o.get(k,0)+c*z
            o={k:z for k,z in o.items() if z};break
    else: o={word:F(1)}
    _nf[key]=o
    return o
def canon(w,v):
    """rewrite a state in the PBW basis (words with weakly increasing (mode,index))"""
    o={}
    for k,c in v.items():
        for k2,z in _canon(w,k).items(): o[k2]=o.get(k2,0)+c*z
    return {k:z for k,z in o.items() if z}
