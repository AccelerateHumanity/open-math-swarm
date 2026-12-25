"""Independent referee checks (no import from the claimant's scripts)."""
import numpy as np, itertools, random, math, sympy as sp
def comps(N,mask):            # bit i set = edge (i,i+1) merged
    out=[];a=1
    for i in range(N-1):
        if mask>>i&1:a+=1
        else: out.append(a);a=1
    return out+[a]
def basis(N,r,k):
    m=N-r;B=[]
    for S in range(1<<(N-1)):
        if bin(S).count('1')!=k: continue
        c=comps(N,S)
        for xs in itertools.combinations(range(len(c)),m):
            B.append(tuple((a,'X' if i in xs else '1') for i,a in enumerate(c)))
    return B
def dcol(w):                  # literal differential: list of (word,sign)
    out=[];pos=0;earlier=0
    for i in range(len(w)-1):
        earlier+=w[i][0]-1    # edges of S before the wall
        p,q=w[i],w[i+1]
        if not(p[1]=='X'==q[1]):
            l='X' if 'X' in (p[1],q[1]) else '1'
            out.append((w[:i]+((p[0]+q[0],l),)+w[i+2:],(-1)**earlier))
    return out
def dmat(B,C):
    ix={w:i for i,w in enumerate(C)};M=np.zeros((len(C),len(B)))
    for j,w in enumerate(B):
        for v,s in dcol(w): M[ix[v],j]+=s
    return M
def rule(w):
    dg=sum((a-1)*(2 if l=='X' else 1) for a,l in w);mv=[]
    for i in range(len(w)-1):
        (a,p),(b,q)=w[i],w[i+1];n=a+b
        if (p,q)!=('X','X'):dg+=1
        if (p,q)==('X','X'): new=[((j,'X'),(n-j,'X')) for j in range(1,n) if j!=a]
        elif (p,q)==('1','X'): new=[((j,'X'),(n-j,'1')) for j in range(1,a+1)]
        elif (p,q)==('X','1'): new=[((n-j,'1'),(j,'X')) for j in range(1,b+1)]
        else:new=[]
        mv+=[w[:i]+t+w[i+2:] for t in new]
    return dg,mv
def marks(w):                 # occupied-cell sets, one per marking; also cell layout
    opts=[];pos=1;lay=[]
    for a,l in w:
        q=a if l=='1' else a-1;cells=list(range(pos,pos+q));lay.append((cells,pos-1,pos+q,l,a))
        opts.append([[c for c in cells if c!=x] for x in cells] if l=='1' else [cells]);pos+=q+1
    return [sum(t,[]) for t in itertools.product(*opts)],lay
contact=lambda w:sum(w[i][1]=='1'==w[i+1][1] for i in range(len(w)-1))
if __name__=="__main__":
    # 1 spectra + Lemma 1
    for N in range(2,9):
        res=[]
        for r in range(N+1):
            Bs=[basis(N,r,k) for k in range(r+2)]
            ds=[dmat(Bs[k],Bs[k+1]) for k in range(r+1)]
            for k in range(r+1):
                if not Bs[k]:continue
                L=ds[k].T@ds[k]
                if k: L=L+ds[k-1]@ds[k-1].T; assert not (ds[k]@ds[k-1]).any()
                ix={w:i for i,w in enumerate(Bs[k])};M=np.zeros(L.shape)
                for w in Bs[k]:
                    g,mv=rule(w);M[ix[w],ix[w]]+=g
                    assert len(set(mv))==len(mv)
                    for v in mv:M[ix[v],ix[w]]+=1
                assert (abs(L)==M).all(),(N,r,k)
                e=np.linalg.eigvalsh(L);e=e[e>1e-8]
                if len(e):res.append((e[0],k,2*r-N+k))
        lo=min(res)[0];print('n',N-1,round(lo,7),round(2-2*math.cos(math.pi/(N+1)),7),'attained (i,q):',[(k,q) for v,k,q in res if v<lo+1e-8],flush=True)
    # 2 Lemma 3 with random (signed) h,G, words up to size 9
    rng=np.random.default_rng(1);random.seed(1);mx=0;cnt=0
    def lem3(w):
        P,lay=marks(w);s=sum(l=='1' for a,l in w);K=sum(a for a,l in w)+s-1
        G=rng.normal(size=(K+2,K+2));G=G+G.T;h=rng.normal(size=K+2)
        F=lambda p:sum(h[e] for e in p)+sum(G[e,f] for e,f in itertools.combinations(p,2))
        phi=lambda u:sum(F(p) for p in marks(u)[0])
        g,mv=rule(w);lhs=(g*phi(w)-sum(map(phi,mv)))/len(P)
        EF=phi(w)/len(P);rhs=contact(w)*EF;n=len(lay)
        for i,(cells,y0,y1,l,a) in enumerate(lay):
            wt=1 if l=='X' else .5
            for y,j in((y0,i-1),(y1,i+1)):
                if j<0 or j>=n or (l=='1'==lay[j][3]): rhs+=(a-1)*wt*EF;continue
                rhs+=wt*sum(h[e]-h[y]+sum(G[e,f]-G[y,f] for f in p if f!=e) for p in P for e in p if e in cells)/len(P)
        return abs(lhs-rhs)
    for a in range(1,11):
        for b in range(1,11):
            for w in(((a,'1'),(b,'X')),((b,'X'),(a,'1')),((2,'1'),(a,'1'),(b,'X'),(2,'X'))): mx=max(mx,lem3(w));cnt+=1
    for _ in range(1500):
        N=random.randint(3,9);S=random.getrandbits(N-1);w=tuple((a,random.choice('1X')) for a in comps(N,S));mx=max(mx,lem3(w));cnt+=1
    print('Lemma 3 max error',mx,'words',cnt)
    # 3 Lemma 5 directly from the definition
    worst={}
    for K in range(2,71):
        t=math.pi/(K+2);lam=2-2*math.cos(t);H=np.sin(t*np.arange(K+3));H[K+2]=0
        I=np.arange(K+2);G=H[np.minimum.outer(I,I)]*H[np.maximum.outer(I,I)+1]
        for y in range(K+1):
            for z in range(y+3,K+2):
                q=z-y-1
                if q>3 and K+2<8:continue
                T=G[y+1:z,y+1:z];s=T.sum()-np.trace(T)
                R=2*s-(q-1)*(G[y,y+1:z].sum()+G[z,y+1:z].sum())
                key=min(q,6);worst[key]=min(worst.get(key,99),R/lam/s)
    print('Lemma 5 min ratio (need 2), by q (6 = 6 or more):',worst)
    # 4 n=4 identities, power sums, n=5,6 constants
    x=sp.symbols('x');lam=4*sp.sin(x)**2
    def Q(f,n):
        E=sp.Rational(n+1,2);h=[f(2*x*(-E+i)) for i in range(n+2)];W=sum(h[1:-1])
        S=sum(h[i]*h[j] for i in range(1,n+1) for j in range(i+2,n+1))
        return 4*S-(n-2)*(h[0]*(W-h[1])+h[-1]*(W-h[-2]))-4*lam*S
    u=sp.sin(x)
    ce=Q(sp.cos,4)-4*(2*sp.cos(x)+sp.cos(3*x))*4*u**2*sp.cos(x);co=Q(sp.sin,4)-16*u**3*sp.sin(3*x)
    print('n=4 residues',[max(abs(sp.N(z.subs(x,sp.Rational(j,17)),40)) for j in range(1,30)) for z in(ce,co)])
    L=2-2*math.cos(math.pi/8)
    for n in range(5,400):
        E=(n+1)/2;I=np.arange(-E+1,E-.5);w=I*(E*E-I*I)/6
        assert (I*I*(E*E-I*I)).sum()<=4*E**5/15+1e-6*E**5 and (36*w*w).sum()<=16*E**7/105*(1+1e-9)
        Phi=(n-2)*(n*(n+5)/12*(2*(n-4)-4*L*(n-3))+n*(1-4*L)+2)
        if n>=7: assert Phi>E**3
        else:
            po=(n*n-1)*(n-2)/2-6*math.pi*(I*w)[1:-1].sum()-math.pi/2*w[-1]*(n-2)*(7-n)-1.5*math.pi**2*L*(w*w).sum()
            print('n',n,'odd/E^2',po/E**2,'Phi',Phi)
    # 5 supersolution + Prop 6 on random large words, exact M action
    m1=m2=m3=9
    for _ in range(6000):
        N=random.randint(5,17);pr=random.random();pe=random.random()*.6
        S=sum((random.random()<pe)<<i for i in range(N-1));c=comps(N,S);w=tuple((a,'1' if random.random()<pr else 'X') for a in c)
        s=sum(l=='1' for a,l in w);k=N-len(w)
        if k<1 or s<1 or (s>1 and k<2) or np.prod([a for a,l in w if l=='1'])>200:continue
        ls=2-2*math.cos(math.pi/(N+1));g,mv=rule(w)
        if s==1:
            phi=lambda v:sum(math.sin(math.pi*e/(N+1)) for p in marks(v)[0] for e in p)
            m1=min(m1,(g*phi(w)-sum(map(phi,mv)))/phi(w)/ls);continue
        if N+s+1<8:continue
        t=math.pi/(N+s+1);H=[math.sin(t*i) for i in range(N+s+2)]
        phi=lambda v:sum(H[e]*H[f+1] for p in marks(v)[0] for e,f in itertools.combinations(p,2))
        vals=[phi(v) for v in mv];p0=phi(w);r=(g*p0-sum(vals))/p0
        m2=min(m2,(r-contact(w))/(2*(2-2*math.cos(t))))
        if 2*s+k<=N+1:
            c_=lambda v:1+(1/(4*N) if 3*s>N and not contact(v) else 0)
            m3=min(m3,(g*p0*c_(w)-sum(c_(v)*z for v,z in zip(mv,vals)))/(p0*c_(w))/ls)
    print('ratios (need >=1): case B',m1,' Prop 6',m2,' case C(ii)',m3)
