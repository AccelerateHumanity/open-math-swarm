"""Numerical tests of the lemmas in writeup.md.
For each finite Weyl coset W.phi and each d>=2 (k=1), enumerate the images x = w.phi of ALL good
non-extendable (d,2)-periodic elements straight from the combinatorial definition
   x I = I, x^d = phi^d, l(x^i) = (2i/d) l(w_I w_0) for 2i<=d, and
   V = ker(x-zeta) has maximal dimension with C_W(V) = W_I  (Theorem 8.3 + Lemma 8.6 of Digne-Michel).
Then test
 (A) sign pattern lemma, (B) images are W-conjugate, (C) every flow step gives T(C,xC)T(xC,xC')=T(C,C')T(C',xC')
     by length-additivity in one of the two directions, exactly as claimed,
 (D) INDEPENDENT of the proof: the set of all these w is connected under elementary ribbon conjugations
     inside W, i.e. b phi -> r^{-1} b phi r, r an atom of the ribbon category, result again a lift of an element of W.
Roots are integer vectors in the simple-root basis; elements are permutations of the roots.
"""
import sys, itertools, random, math
import numpy as np
random.seed(1)

def cartan(t,n):
    C=2*np.eye(n,dtype=int)
    def e(i,j,a=-1,b=-1): C[i,j]=a; C[j,i]=b
    if t in 'ABC':
        for i in range(n-1): e(i,i+1)
        if t=='B': C[n-2,n-1]=-2
    elif t=='D':
        for i in range(n-2): e(i,i+1)
        e(n-3,n-1)
    elif t=='E':
        for a,b in [(0,2),(2,3),(3,4),(4,5),(1,3)][:n-1]: e(a,b)
    elif t=='F':
        e(0,1); e(1,2,-2,-1); e(2,3)
    elif t=='G': e(0,1,-3,-1)
    return C

def run(name,t,n,diag=None):
    C=cartan(t,n); phi=list(diag) if diag else list(range(n))
    assert all(C[phi[i],phi[j]]==C[i,j] for i in range(n) for j in range(n))
    # s_i(a_j)=a_j - C[i][j] a_i
    def refl(i,v):
        v=list(v); v[i]-=sum(int(C[i,j])*v[j] for j in range(n)); return tuple(v)
    simple=[tuple(int(i==j) for j in range(n)) for i in range(n)]
    roots=set(simple); fr=list(simple)
    while fr:
        nf=[]
        for v in fr:
            for i in range(n):
                u=refl(i,v)
                if u not in roots: roots.add(u); nf.append(u)
        fr=nf
    pos=sorted([r for r in roots if min(r)>=0],key=lambda r:(sum(r),r)); N=len(pos)
    R=pos+[tuple(-a for a in r) for r in pos]; ix={r:i for i,r in enumerate(R)}
    # put simples as indices
    sidx=[ix[s] for s in simple]; M=2*N
    S=[tuple(ix[refl(i,r)] for r in R) for i in range(n)]
    P=tuple(ix[tuple(r[phi.index(j)] for j in range(n))] for r in R)  # phi(a_i)=a_phi(i)
    mul=lambda a,b: tuple([a[k] for k in b])
    ide=tuple(range(M))
    def inv(a):
        b=[0]*M
        for i,x in enumerate(a): b[x]=i
        return tuple(b)
    ln=lambda a: sum(1 for k in range(N) if a[k]>=N)
    def pw(a,m):
        r=ide
        for _ in range(m): r=mul(r,a)
        return r
    W=[ide]; seen={ide}; k=0
    while k<len(W):
        for s in S:
            y=mul(W[k],s)
            if y not in seen: seen.add(y); W.append(y)
        k+=1
    Ro=np.array(R)
    def mat(a): return np.array([R[a[sidx[i]]] for i in range(n)]).T   # on root span, col i = image of a_i
    # invariant form
    Dg=[1.0]*n
    done={0}; st=[0]
    while st:
        i=st.pop()
        for j in range(n):
            if j not in done and C[i,j]!=0: Dg[j]=Dg[i]*C[i,j]/C[j,i]; done.add(j); st.append(j)
    B=np.array([[Dg[i]*C[i,j] for j in range(n)] for i in range(n)]);assert np.allclose(B,B.T)
    # C[i][j]=<a_i^v,a_j>, so (a_i,a_j)=C[i][j](a_i,a_i)/2
    om=np.linalg.inv(B)   # columns = dual basis vectors (in simple-root coords)
    def supp(I): return [k for k in range(N) if all(R[k][j]==0 for j in range(n) if j not in I)]
    subs=[frozenset(c) for r in range(n+1) for c in itertools.combinations(range(n),r)]
    longest={}
    for I in subs:
        w=ide; go=True
        while go:
            go=False
            for i in I:
                if w[sidx[i]]<N: w=mul(w,S[i]); go=True
        longest[I]=w
    order=1
    q=P
    while q!=ide: q=mul(q,P); order+=1
    maxrank={}
    X=[mul(w,P) for w in W]
    pp=[ide]
    for _ in range(80): pp.append(mul(pp[-1],P))
    bad=0
    # candidates by d
    byd={}
    ordbound=max(60,1)
    for x in X:
        y=x; d=1
        # eigenvalue ranks: compute only for x with x^d=phi^d
        for d in range(1,37):
            if y==pp[d]:
                byd.setdefault(d,[]).append(x)
            y=mul(y,x)
    out=[]
    for d in sorted(byd):
        if d<2: continue
        z=np.exp(2j*math.pi/d)
        # the ranks: every zeta-eigenspace of max dim occurs for some x with x^d=phi^d (Theorem 8.1)
        good=[]
        ranks={}
        for x in byd[d]:
            m=mat(x); tr=0; y=ide; L=d*order
            # dim ker(x-z) = 1/L sum z^-i tr(x^i)  (x^d=phi^d so x^(d*order)=1)
            for i in range(L):
                tr+=z**(-i)*np.trace(mat(y)); y=mul(y,x)
            r=int(round((tr/L).real)); ranks[x]=r
        mx=max(ranks.values())
        if mx==0: continue
        for x in byd[d]:
            if ranks[x]!=mx: continue
            J=[I for I in subs if {x[sidx[i]] for i in I}=={sidx[i] for i in I}
               and all(ln(pw(x,i))*d==2*i*(N-len(supp(I))) for i in range(1,d//2+1))]
            if not J: continue
            L=d*order; Pz=sum(z**(-i)*mat(pw(x,i)).astype(complex) for i in range(L))/L
            u_,s_,vh=np.linalg.svd(Pz); Vb=u_[:,:mx]
            cv={k for k in range(N) if np.all(abs((Ro[k]@B)@Vb)<1e-8)}
            for I in J:
                if cv==set(supp(I)): good.append((x,I))
        if not good: out.append((d,mx,0)); continue
        gs=set(good); e=d//2
        # (A)
        for x,I in good:
            si=set(supp(I)); si|={k+N for k in si}
            for a in range(M):
                if a in si: continue
                s=[];b=a
                for i in range(d): s.append(b<N); b=x[b]
                assert (b<N)==s[0]
                ch=[i for i in range(d) if s[i]!=s[i-1]]
                assert len(ch)==2 and abs(abs(ch[1]-ch[0])*2-d)<=1,(name,d,s)
        # (B)
        x0=good[0][0]
        cls={mul(mul(w,x0),inv(w)) for w in W} if len(W)<3000 else None
        if cls is None:
            cls={x0}; st=[x0]
            while st:
                y=st.pop()
                for s in S:
                    q=mul(mul(s,y),s)
                    if q not in cls: cls.add(q); st.append(q)
        assert all(x in cls for x,I in good),(name,d)
        # (D)
        par={g:g for g in good}          # union-find: edges are used in both directions
        def find(a):
            while par[a]!=a: par[a]=par[par[a]]; a=par[a]
            return a
        for g in good:
            for x,I in [g]:
                w=mul(x,inv(P))
                for s in range(n):
                    if s in I: continue
                    # connected component of s in I+s
                    K={s};ch=True
                    while ch:
                        ch=False
                        for j in I:
                            if j not in K and any(C[j,q] for q in K): K.add(j); ch=True
                    r=mul(longest[frozenset(K-{s})],longest[frozenset(K)])  # atom v(s,I), I-reduced
                    ri=inv(r); I2=frozenset(sidx.index(ri[sidx[i]]) for i in I)
                    y=mul(mul(ri,x),r)      # r^-1 x r ; b' phi = r^-1 b phi r
                    # braid equality b.phi(r) = r.b' certified by both sides being reduced in W
                    if (y,I2) not in gs: continue
                    pr=mul(mul(P,r),inv(P))
                    if ln(mul(w,pr))==ln(w)+ln(r) and ln(mul(r,mul(y,inv(P))))==ln(r)+ln(y):
                        par[find((x,I))]=find((y,I2))
        nc=len({find(g) for g in good})
        # (C) flow
        steps=0; crossings=0
        for x,I in random.sample(good,min(len(good),12)):
            mx_=mat(x).astype(float); Ic=[j for j in range(n) if j not in I]
            p=sum(random.uniform(.2,1)*om[:,j] for j in Ic)
            # average over psi=phi^d
            ps=mat(pp[d]).astype(float); a=np.zeros(n); q=p.copy()
            for _ in range(order): a+=q; q=ps@q
            p=a/order
            out_=[k for k in range(N) if k not in set(supp(I))]
            A=Ro[out_]@B
            sg=lambda q:(lambda v:(v>0).tolist() if min(abs(v))>1e-11*max(abs(v)) else None)(A@q)
            def seps(a,b): return {i for i in range(len(a)) if a[i]!=b[i]}
            def check(a,xa,b,xb):   # T(a,xa)T(xa,xb) and T(a,b)T(b,xb) both additive
                return not (seps(a,xa)&seps(xa,xb)) and not (seps(a,b)&seps(b,xb))
            xe=np.linalg.matrix_power(mx_,e)
            assert all(sg(p))
            if d%2==0:
                q=p-xe@p; assert all(sg(q)); p=q; Y=np.eye(n) if d==2 else mx_ ; 
            for _ in range(0 if d==2 else 40):
                t=random.uniform(.6,.97)
                q=p+t*(mx_@p) if d%2==0 else p-t*(xe@p)
                a,b,xa,xb=sg(p),sg(q),sg(mx_@p),sg(mx_@q)
                if None in (a,b,xa,xb): t*=.991; q=p+t*(mx_@p) if d%2==0 else p-t*(xe@p); b,xb=sg(q),sg(mx_@q)
                assert (check(a,xa,b,xb) if d%2==0 else check(b,xb,a,xa)),(name,d)
                steps+=1; crossings+= a!=b
                p=q/np.linalg.norm(q)
            # limit is in Re V
            v=sum(z**(-i)*(np.linalg.matrix_power(mx_,i)@p) for i in range(d))/d
            res=np.linalg.norm(p-2*v.real) if d>2 else np.linalg.norm(p-v.real)
            assert min(abs(A@v))>1e-6*np.linalg.norm(v)
            if d>2: assert res<.5,(res,d)
        Is=sorted({tuple(sorted(I)) for _,I in good},key=len)
        assert len({len(i) for i in Is})==1
        out.append((d,mx,len(good),'|I|=%d'%len(Is[0]),'comps=%d'%nc,'steps=%d cross=%d'%(steps,crossings)))
    print(name,'|W|=%d'%len(W)); [print('   ',o) for o in out]; sys.stdout.flush()

T={'A2':('A',2),'A3':('A',3),'A4':('A',4),'A5':('A',5),'B2':('B',2),'B3':('B',3),'B4':('B',4),'G2':('G',2),'D4':('D',4),'F4':('F',4),
 '2A2':('A',2,[1,0]),'2A3':('A',3,[2,1,0]),'2A4':('A',4,[3,2,1,0]),'2A5':('A',5,[4,3,2,1,0]),
 '2D4':('D',4,[0,1,3,2]),'3D4':('D',4,[2,1,3,0]),'D5':('D',5),'2D5':('D',5,[0,1,2,4,3]),'B5':('B',5),'A6':('A',6),'2A6':('A',6,[5,4,3,2,1,0])}
for nm in sys.argv[1:]: run(nm,*T[nm])
