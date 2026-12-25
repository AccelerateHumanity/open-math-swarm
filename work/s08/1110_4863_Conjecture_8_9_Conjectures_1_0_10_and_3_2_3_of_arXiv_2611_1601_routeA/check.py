"""Exhaustive check in small types (k=1): all good non-extendable (d,2)-periodic
elements form ONE cyclic conjugacy class of the ribbon category, and the key
lemma of the proof (first harmonic of the orbit polygon is regular)."""
import sys, numpy as np, itertools, math
def coxeter(t,n):
    m={}
    def e(i,j,v=3): m[i,j]=m[j,i]=v
    if t in'ABH':
        for i in range(n-1): e(i,i+1)
        if t=='B': e(0,1,4)
        if t=='H': e(0,1,5)
    if t=='F': e(0,1);e(1,2,4);e(2,3)
    if t=='D':
        e(0,2);e(1,2)
        for i in range(2,n-1): e(i,i+1)
    if t=='E':
        e(0,2);e(1,3)
        for i in range(2,n-1): e(i,i+1)
    if t=='I': return 2,{(0,1):n,(1,0):n}
    return n,m
class Cox:
    def __init__(s,t,n,phi=None):
        n,m=coxeter(t,n); s.n=n; phi=phi or list(range(n)); s.phi=phi
        G=np.array([[1. if i==j else -math.cos(math.pi/m.get((i,j),2)) for j in range(n)] for i in range(n)])
        s.G=G; roots=[tuple(np.eye(n)[i]) for i in range(n)]
        key=lambda v:tuple(np.round(np.array(v)+0.0,6)+0.0)
        idx={key(r):i for i,r in enumerate(roots)}; k=0
        def refl(i,v): v=np.array(v); v=v.copy(); v[i]-=2*(G[i]@v); return v
        while k<len(roots):
            for i in range(n):
                v=refl(i,roots[k])
                if key(v) not in idx: idx[key(v)]=len(roots); roots.append(tuple(v))
            k+=1
        s.R=np.array(roots); N=len(roots); s.N=N
        s.pos=np.array([r.min()>-1e-6 for r in s.R])
        s.gen=[tuple(idx[key(refl(i,r))] for r in roots) for i in range(n)]
        P=np.zeros((n,n)); 
        for i in range(n): P[phi[i],i]=1
        s.f=tuple(idx[key(P@r)] for r in s.R); s.fi=s.inv(s.f)
        s.id=tuple(range(N))
        s.posl=[bool(x) for x in s.pos]
        s.w0=s.long(range(n))
    def mul(s,a,b): return tuple([a[x] for x in b])      # a after b
    def inv(s,a):
        r=[0]*len(a)
        for i,x in enumerate(a): r[x]=i
        return tuple(r)
    def ph(s,a): return s.mul(s.f,s.mul(a,s.fi))
    def len(s,a): return sum(1 for i in range(s.N) if s.posl[i] and not s.posl[a[i]])
    def ld(s,a):  # left descents
        b=s.inv(a); return [i for i in range(s.n) if not s.posl[b[i]]]
    def long(s,I):
        w=s.id; I=list(I)
        while True:
            for i in I:
                if s.posl[w[i]]: w=s.mul(w,s.gen[i]);break
            else: return w
    def elements(s):
        seen={s.id};fr=[s.id]
        while fr:
            nx=[]
            for a in fr:
                for g in s.gen:
                    b=s.mul(a,g)
                    if b not in seen: seen.add(b);nx.append(b)
            fr=nx
        return seen
    # braid monoid: left normal form, tuple of simples
    def push(s,nf,b):   # normalise the product nf*b, b simple
        L=list(nf)+[b]
        i=len(L)-2
        while i>=0:
            a,c=L[i],L[i+1]; ch=False
            while True:
                rd=[j for j in s.ld(c) if s.posl[a[j]]]
                if not rd: break
                g=s.gen[rd[0]]; a=s.mul(a,g); c=s.mul(g,c); ch=True
            L[i],L[i+1]=a,c
            if not ch: break
            i-=1
        while L and L[-1]==s.id: L.pop()
        return tuple(L)
    def ldiv(s,v,nf):  # v^{-1} nf, or None; v simple
        if v==s.id: return nf
        if not nf: return None
        # v | b iff v | first factor
        u=s.mul(s.inv(v),nf[0])
        if s.len(u)+s.len(v)!=s.len(nf[0]): return None
        out=()
        for y in (u,)+nf[1:]:
            if y!=s.id: out=s.push(out,y)
        return out
def run(name,C,ds):
    els=C.elements(); print(name,'|W|=',len(els),flush=True)
    npos=C.N//2; L0=npos
    f=C.f
    mat=lambda p: C.R[list(p[:C.n])].T   # columns: images of simple roots
    for d in ds:
        z=np.exp(2j*np.pi/d); good=[];best=0;cands=[]
        fd=C.id
        for _ in range(d): fd=C.mul(fd,f)
        for w in els:
            x=C.mul(w,f); p=x;lens=[C.len(x)]; ok=True
            for i in range(2,d//2+1):
                p=C.mul(p,x)
                if C.len(p)!=i*lens[0]: ok=False;break
            if not ok: continue
            p=C.id
            for i in range(d): p=C.mul(p,x)
            if p!=fd: continue
            I=tuple(range(C.n)); 
            M=mat(x); U,S,Vh=np.linalg.svd(M-z*np.eye(C.n)); r=int((S<1e-7).sum())
            if r==0: continue
            V=Vh[C.n-r:].conj().T
            orth=[i for i in range(C.N) if np.abs(C.R[i]@C.G@V).max()<1e-6]
            I=frozenset(i for i in orth if i<C.n)
            if len([o for o in orth])!=2*C.len(C.long(I)): continue
            if 2*(npos-C.len(C.long(I)))!=d*lens[0]: continue
            if frozenset(x[i] for i in I)!=I: continue
            cands.append((r,w,I))
        if not cands: print('  d',d,'none (zeta not an eigenvalue)');continue
        best=max(c[0] for c in cands); good={((w,),I) for r,w,I in cands if r==best}
        # key lemma: projection of the face vector p0 to the zeta-eigenspace is regular
        dual=np.linalg.inv(C.G); bad=0
        for (nf,I) in good:
            x=C.mul(nf[0],f); M=mat(x); o=2*d*6
            p0=sum((dual[:,i] for i in range(C.n) if i not in I),np.zeros(C.n))
            q=np.zeros(C.n,complex);v=p0.copy()
            for j in range(d): q=q+np.exp(-2j*np.pi*j/d)*v; v=M@v
            assert np.allclose(v,p0)
            for i in range(C.N):
                val=abs(C.R[i]@C.G@q); inI=all(abs(C.R[i][j])<1e-6 for j in range(C.n) if j not in I)
                if inI!=(val<1e-6): bad+=1
        # BFS by ribbon atoms v(J,I) dividing the element
        st=next(iter(good)); seen={st};fr=[st]
        while fr:
            nx=[]
            for nf,I in fr:
                for s in range(C.n):
                    if s in I: continue
                    v=C.mul(C.long(I),C.long(set(I)|{s}))
                    y=C.ldiv(v,nf)
                    if y is None: continue
                    vi=C.inv(v); J=frozenset(vi[i] for i in I)
                    b=(C.push(y,C.ph(v)),J)
                    if b not in seen: seen.add(b);nx.append(b)
            fr=nx
        print('  d',d,'rank',best,'|I|',sorted({len(I) for _,I in good}),'good elements',len(good),
          'reached',len(good&seen),'cyclic class size',len(seen),'ONE CLASS' if good<=seen else '*** SEVERAL ***','lemma failures',bad,flush=True)
if __name__=='__main__':
    T={'A4':('A',4,None),'2A4':('A',4,[3,2,1,0]),'A5':('A',5,None),'2A5':('A',5,[4,3,2,1,0]),'B4':('B',4,None),
     'D4':('D',4,None),'2D4':('D',4,[1,0,2,3]),'3D4':('D',4,[1,3,2,0]),'D5':('D',5,None),'2D5':('D',5,[1,0,2,3,4]),
     'F4':('F',4,None),'2F4':('F',4,[3,2,1,0]),'2B2':('I',4,[1,0]),'2G2':('I',6,[1,0]),'H3':('H',3,None),'A6':('A',6,None),'2A6':('A',6,[5,4,3,2,1,0]),
     'E6':('E',6,None),'2E6':('E',6,[5,1,4,3,2,0]),'B5':('B',5,None),'H4':('H',4,None)}
    for a in sys.argv[1:]:
        t,n,p=T[a]; run(a,Cox(t,n,p),range(2,31))
