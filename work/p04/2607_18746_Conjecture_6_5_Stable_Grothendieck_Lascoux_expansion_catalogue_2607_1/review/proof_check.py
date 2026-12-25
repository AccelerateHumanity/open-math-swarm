"""Independent recheck of the proof in solution.lean (0-based indices as in Lean; beta is a variable, last exponent slot).
1 operator identities, 2 insertion lemma (Zop_Es, Zop_al, Zop_al_iter), 3 Gc against the definition,
4 the symbolic affine algorithm that the proof describes, run on codes N*code(u) and compared with Gc / the definition."""
import itertools, random, sys, time
from functools import lru_cache
random.seed(7)
def add(f,g,c=1):
    r=dict(f)
    for k,v in g.items():
        t=r.get(k,0)+c*v
        if t: r[k]=t
        else: r.pop(k,None)
    return r
def mm(f,idx,e=1):            # multiply by prod x_i^e, idx may contain -1 (beta)
    o={}
    for k,v in f.items():
        l=list(k)
        for i in idx: l[i]+=e
        o[tuple(l)]=v
    return o
def dd(i,f):
    r={}
    for k,v in f.items():
        a,b=k[i],k[i+1]; s=1
        if a<b: a,b,s=b,a,-1
        for t in range(b,a):
            l=list(k); l[i]=t; l[i+1]=a+b-1-t; l=tuple(l); r[l]=r.get(l,0)+s*v
    return {k:v for k,v in r.items() if v}
def T(i,f): return add(f,mm(f,[i,-1]))
def D(i,f): return dd(i,T(i+1,f))
def p(i,f): return dd(i,mm(T(i+1,f),[i]))
def sh(f):
    assert all(k[-2]==0 for k in f); return {(0,)+k[:-2]+k[-1:]:v for k,v in f.items()}
def Es(s,k,f):
    for i in range(s,s+k): f=p(i,f)
    return f
def Z(s,W,f):
    if not W: return f
    g=Z(s+1,W[1:],f)
    return mm(g,[s]) if W[0]=='S' else Es(s,len(W)-1,T(s,g))
def leads(W):
    r=[]
    for j,c in enumerate(W):
        if c=='T': break
        r.append((j,W[:j]+'T'+W[j+1:]))
    return r
def al(y,r,f): return Es(0,r,mm(sh(f),[0],y))
def el(y,j,f): return Es(0,j,mm(sh(f),[0],y+1))
def rnd(n,used,deg=2,t=4):
    f={}
    for _ in range(t):
        k=[0]*(n+1)
        for i in range(used): k[i]=random.randint(0,deg)
        k[n]=random.randint(0,1); f=add(f,{tuple(k):random.choice([-2,-1,1,3])})
    return f
b=lambda f: mm(f,[-1])
# 1
for _ in range(60):
    f=rnd(5,5); i=random.randint(0,2)
    assert p(i,p(i,f))==p(i,f) and p(i,p(i+1,p(i,f)))==p(i+1,p(i,p(i+1,f)))
    M=mm(T(i+1,f),[i])
    assert mm(p(i,f),[i])==add(p(i,mm(f,[i+1])),M)
    assert T(i,p(i,f))==add(p(i,T(i+1,f)),b(M))
    assert T(i,mm(p(i,f),[i+1]))==add(p(i,M),M,-1)
    g=p(i,f)
    assert p(i,T(i,mm(g,[i+1])))=={} and p(i,mm(g,[i+1]))==add({},b(mm(g,[i,i+1])),-1)
    assert D(i,mm(f,[i]))==p(i,f) and D(i+1,p(i,p(i+1,f)))==p(i,p(i+1,D(i,f)))
print("1 operator identities ok")
# 2
cnt=0
for r in range(1,5):
  for W in map(''.join,itertools.product('ST',repeat=r)):
    n=r+3; g=rnd(n,r+1); R=Es(0,r,Z(1,W,g))
    if 'T' in W: R=add(R,b(Es(0,r-1,mm(Z(1,W,g),[0]))))
    for j,V in leads(W): R=add(R,Es(0,j,mm(Z(1,V,g),[0])))
    assert Z(0,W,Es(0,r,g))==R
    if r<=3:
      for y in (0,1):
        n=8; f=rnd(n,r,1,2)
        def K(q,V):
            h=Z(0,V,f)
            for _ in range(q): h=al(y,r,h)
            if q:
                for j,U in leads(V): h=add(h,el(y,j,K(q-1,U)))
            return h
        h=f
        for q in range(3):
            h=al(y,r,h); R=K(q+1,W)
            if 'T' in W: R=add(R,b(el(y,r-1,K(q,W))))
            assert Z(0,W,h)==R; cnt+=1
        for j in range(r):
            assert al(y,r,el(y,j,f))==add({},b(el(y,j,el(y,r-1,f))),-1)
            assert el(y,r,el(y,j,f))==el(y,j,el(y,r-1,f))
print("2 insertion lemmas ok",cnt)
# 3
@lru_cache(None)
def _Gdef(c):
    n=len(c)
    for i in range(n-1):
        if c[i]<=c[i+1]:
            l=list(c); l[i],l[i+1]=c[i+1]+1,c[i]; return D(i,_Gdef(tuple(l)))
    assert c==tuple(range(n-1,-1,-1)); return {c+(0,):1}
def Gc(h,c,n):
    if h==0: return {(0,)*(n+1):1}
    z=min(c[:h]); j=list(c[:h]).index(z)
    f=mm(Gc(h-1,[c[k]-z-1 if k<j else c[k+1]-z for k in range(h-1)],n),range(h),z)
    for k in range(h-2,j-1,-1): f=p(k,f)
    return mm(f,range(j))
for n in range(1,7):
    cs=list(itertools.product(*[range(n-i) for i in range(n)]))
    for c in cs: assert _Gdef(c)==Gc(n,c,n)
_Gdef.cache_clear()
print("3 Gc = definition on all codes of S_1..S_6 ok")
# 4 symbolic: entries (g,d), python tuple order = lexicographic; finite list of (e,index) counted with multiplicity
from collections import Counter
one=(0,1)
def pl(a,c): return (a[0]+c[0],a[1]+c[1])
def mi(a,c): return (a[0]-c[0],a[1]-c[1])
def swp(i,a): l=list(a); l[i],l[i+1]=l[i+1],l[i]; return tuple(l)
def op(i,a): return swp(i,a) if a[i]>a[i+1] else a
def ins(y,j,a):
    a=(y,)+a
    assert all(t<=y for t in a)
    for i in range(j): a=op(i,a)
    return a
def lin(F,C):
    o=Counter()
    for (e,a),m in C.items():
        for (e2,a2),m2 in F(a).items(): o[e+e2,a2]+=m*m2
    return o
def bt(C): return Counter({(e+1,a):m for (e,a),m in C.items()})
@lru_cache(None)
def ZL(W,a):                    # Prop. ZPos, a has fixed length; sorted before / after r
    r=len(W); M=max(a) if a else (0,0)
    if r==0: return Counter({(0,a):1})
    assert all(a[i]>=a[i+1] for i in range(len(a)-1) if i!=r-1)
    if len(a)==r or a[r]<=a[0]:
        m=a[0]; C=ZL(W[1:],a[1:])
        if W[0]=='S': R=lin(lambda c:Counter({(0,ins(pl(m,one),0,c)):1}),C)
        else: R=lin(lambda c:Counter({(0,ins(m,r-1,c)):1,(1,ins(pl(m,one),r-1,c)):1}) if max(c,default=m)<=m else Counter(),C)
    else:
        y=a[r]; q=0
        while r+q<len(a) and a[r+q]==y: q+=1
        c=a[:r]+a[r+q:]; up=pl(y,one)
        def K(t,V):
            C=ZL(V,c)
            for _ in range(t): C=lin(lambda x:Counter({(0,ins(y,r,x)):1}),C)
            C=Counter(C)
            if t:
                for j,U in leads(V): C+=lin(lambda x,j=j:Counter({(0,ins(up,j,x)):1}),K(t-1,U))
            return C
        R=K(q,W)
        if 'T' in W: R=R+bt(lin(lambda x:Counter({(0,ins(up,r-1,x)):1}),K(q-1,W)))
    for (e,x),m in R.items(): assert m>0 and max(x)<=pl(M,one) and (max(x)<=M or pl(M,one) in x[:r])
    return R
@lru_cache(None)
def omL(r,a):
    for i in range(len(a)-1):
        if i+1!=r and a[i]<a[i+1]: return lin(lambda x:Counter({(0,op(i,x)):1}),omL(r,swp(i,a)))
    return ZL('S'*r,a)
def GL(h,c,nu):
    if h==0: return Counter({(0,nu):1})
    z=min(c[:h]); j=list(c[:h]).index(z)
    C=GL(h-1,[mi(c[k],pl(z,one)) if k<j else mi(c[k+1],z) for k in range(h-1)],tuple(pl(t,z) if k<h else t for k,t in enumerate(nu)))
    for k in range(h-2,j-1,-1): C=lin(lambda x:Counter({(0,op(k,x)):1}),C)
    return lin(lambda x:omL(j,x),C)
@lru_cache(None)
def L(a):
    for i in range(len(a)-1):
        if a[i]<a[i+1]: return p(i,L(swp(i,a)))
    return {a+(0,):1}
def ev(C,N,h):
    s={}
    for (e,a),m in C.items():
        v=tuple(N*g+d for g,d in a)
        if min(v)<0: return None
        s=add(s,mm(L(v),[-1],e),m)
    return s
res=GL(3,[(1,0),(0,0),(1,0)],((0,0),)*3); print("2143:",dict(res))
assert res==Counter({(0,((1,0),(0,0),(1,0))):1,(0,((1,1),(0,0),(1,-1))):1,(1,((1,1),(0,0),(1,0))):1})
stat=Counter()
def run(c,Ns):
    h=len(c); C=GL(h,[(x,0) for x in c],((0,0),)*h); bad=0
    for N in Ns:
        G=Gc(h,[N*x for x in c],h)
        if ev(C,N,h)!=G: bad=N
    stat[bad]+=1; assert bad<max(Ns)-1,(c,bad); return len(C)
t=time.time(); mx=0
for c in itertools.product(range(4),range(3),range(2)): mx=max(mx,run(c,range(1,9)))
print("4 S_4: last N where the affine list fails:",dict(stat),"max terms",mx,flush=True); stat.clear(); mx=0; nc=0
S5=[c for c in itertools.product(range(5),range(4),range(3),range(2))]; random.shuffle(S5)
for c in S5:
    if time.time()-t>500: break
    mx=max(mx,run(c,range(1,6))); nc+=1; L.cache_clear()
print("  S_5:",nc,"of",len(S5),"codes, N=1..5, last failing N:",dict(stat),"max terms",mx)
