"""Meaning review: (A) paper's 1-based definitions vs (B) literal 0-based Lean definitions, both brute force;
(C) the other multiplication order, for comparison; (D) FS(u,v) by (1.2) vs actual Schubert polynomial products, S_4;
(E) record totals by brute force up to n=9 compared with the authors' stated automaton, and the slope it gives."""
from itertools import permutations
from fractions import Fraction as Q
def mul(a,b): return tuple(a[x] for x in b)            # (a*b)(j)=a(b(j)), 0-based
def inv(a):
    r=[0]*len(a)
    for i,x in enumerate(a): r[x]=i
    return tuple(r)
def sw(i,n): r=list(range(n)); r[i],r[i+1]=r[i+1],r[i]; return tuple(r)
def ln(a): return sum(a[i]>a[j] for i in range(len(a)) for j in range(i+1,len(a)))
def isbool(a):                                          # Boolean iff length = size of support
    n=len(a); m=-1; supp=0
    for i in range(n-1):
        m=max(m,a[i]); supp+= m>i
    return ln(a)==supp
def boolset(n):                                         # literal: products over duplicate-free lists
    B=set()
    for k in range(n):
        for l in permutations(range(n-1),k):
            a=tuple(range(n))
            for i in l: a=mul(a,sw(i,n))
            B.add(a)
    return B
def closure(I,n):
    e=tuple(range(n)); S={e}; st=[e]
    while st:
        a=st.pop()
        for i in I:
            b=mul(a,sw(i,n))
            if b not in S: S.add(b); st.append(b)
    return S
def w0lit(I,n):
    G=closure(I,n); m=max(map(ln,G)); T=[g for g in G if ln(g)==m]; assert len(T)==1; return T[0]
def w0(I,n):
    r=[];i=0
    while i<n:
        j=i
        while j in I: j+=1
        r+=range(j,i-1,-1); i=j+1
    return tuple(r)
def FS1(w): return min(k for k in range(1,len(w)+1) if all(w[i]==i for i in range(k,len(w))))
def Lam(i,w): return sum(any(w[k]>w[j] for k in range(j)) for j in range(i,len(w)))
def FSlean(u,v): return max(Lam(i,u)+Lam(i,v)+i for i in range(1+max(FS1(u),FS1(v))))
def FSpaper(u,v): # 1-based Lambda_i
    L=lambda i,w: sum(1 for j in range(i,len(w)+1) if any(w[k-1]>w[j-1] for k in range(1,j)))
    return max(L(i,u)+L(i,v)+i-1 for i in range(1,2+max(FS1(u),FS1(v))))
for n in range(1,8):
    if n<=7:
        B=boolset(n); assert B=={w for w in permutations(range(n)) if isbool(w)}
    cache={}; L=[];alt=0
    for w in permutations(range(n)):
        x=inv(w); I=tuple(i for i in range(n-1) if x[i+1]<x[i])
        if I not in cache: cache[I]=w0lit(I,n); assert cache[I]==w0(set(I),n)
        if mul(cache[I],w) in B: L.append(w)
        if mul(w,cache[I]) in B: alt+=1
    mean=None
    if n<=5:
        assert all(FSlean(u,v)==FSpaper(u,v) for u in L for v in L)
        mean=float(Q(sum(FSlean(u,v) for u in L for v in L),len(L)**2))
    print(n,"Lev",len(L),"records",sum(n-Lam(0,w) for w in L),"mean FS",mean,"| other order",alt,flush=True)
rec={}
for n in (8,9):
    c=r=0
    for w in permutations(range(n)):
        x=inv(w)
        if isbool(mul(w0({i for i in range(n-1) if x[i+1]<x[i]},n),w)):
            c+=1; m=-1
            for y in w:
                if y>m: r+=1;m=y
    print(n,"Lev",c,"records",r,flush=True)
# D: Schubert polynomials
import sympy as sp
X=sp.symbols('x1:9')
def dd(f,i): return sp.expand(sp.cancel((f-f.subs({X[i]:X[i+1],X[i+1]:X[i]},simultaneous=True))/(X[i]-X[i+1])))
from functools import lru_cache
@lru_cache(None)
def schub(w):
    n=len(w)
    for i in range(n-1):
        if w[i]<w[i+1]: return dd(schub(mul(w,sw(i,n))),i)
    return sp.expand(sp.prod([X[i]**(n-1-i) for i in range(n)]))
def trim(c):
    c=list(c)
    while c and c[-1]==0:c.pop()
    return tuple(c)
def fromcode(c):
    c=list(c); N=max([i+1+x for i,x in enumerate(c)]+[1]); c+= [0]*(N-len(c)); a=list(range(N)); return tuple(a.pop(x) for x in c)
def code(w): return [sum(w[j]<w[i] for j in range(i+1,len(w))) for i in range(len(w))]
# compute Schubert polys through transition-free route: Monk-free expansion by leading exponent (code = reverse-lex leading term)
def pad(w,N): return tuple(w)+tuple(range(len(w),N))
@lru_cache(None)
def sp_dict(w):
    w=w[:FS1(w)]
    # Lascoux transition recursion
    n=len(w); des=[i for i in range(n-1) if w[i]>w[i+1]]
    if not des: return {():1}
    r=des[-1]; s=max(j for j in range(r+1,n) if w[j]<w[r]); v=list(w); v[r],v[s]=v[s],v[r]
    out={}
    for m,c in sp_dict(tuple(v)).items():
        e=list(m)+[0]*(r+1-len(m)); e[r]+=1; e=trim(e); out[e]=out.get(e,0)+c
    ext=[None]+v if False else v
    def add(u):
        for m,c in sp_dict(tuple(u)).items(): out[m]=out.get(m,0)+c
    for i in range(r):
        if v[i]<v[r] and not any(v[i]<v[k]<v[r] for k in range(i+1,r)):
            u=v[:]; u[i],u[r]=u[r],u[i]; add(u)
    return out
S3=list(permutations(range(3)))
for w in S3+[(1,3,0,2),(2,0,3,1),(0,3,1,2),(1,0,3,2)]:
    P=sp.Poly(schub(w),*X[:4]); assert {trim(m):int(c) for m,c in P.terms() if c}==sp_dict(w),w
def FStrue(u,v):
    f={}
    for a,c in sp_dict(u).items():
        for b,d in sp_dict(v).items():
            L=max(len(a),len(b)); e=trim([ (a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(L)]); f[e]=f.get(e,0)+c*d
    N=1
    while f:
        k=max(f,key=lambda m:tuple(reversed(m+(0,)*(12-len(m))))) ; c=f[k]; assert c>0
        w=fromcode(k); N=max(N,FS1(w))
        for m,d in sp_dict(w).items():
            f[m]=f.get(m,0)-c*d
            if f[m]==0: del f[m]
    return N
S4=list(permutations(range(4)))
print("Hardt-Wallach formula = Schubert product on S4xS4:",all(FStrue(u,v)==FSlean(u,v) for u in S4 for v in S4),flush=True)
# E: slope from write-up automaton
T="""s0:s0+1 d2+0 s1+0 vm-1;s1:s0+1 d0+1 s1+0 vp+0;vm:d1+1 vm+0;vp:d0+1 vp+0;d2:d2+0 s1+0 e2+0 vm-1;d1:d2+0 s1+0 e0+0 vm-1
;d0:s0+1 d0+1 d2+0 s1+0 e0+0 vm-1;e2:d0+1 s1+0 e2+0 vp+0;e0:s0+1 d0+1 d0+1 s1+0 e0+0 vp+0"""
T={a.split(':')[0].strip():[(x[:2],int(x[2:])) for x in a.split(':')[1].split()] for a in T.split(';')}
N={s:0 for s in T}; R=dict(N); N['s0']=R['s0']=1; prev=None
for n in range(1,1001):
    c=sum(N[s] for s in('s0','s1','d0','e0')); r=sum(R[s] for s in('s0','s1','d0','e0'))
    if n<=9: print("automaton",n,c,r)
    if n in(999,1000):
        m=Q(r,c); 
        if prev is not None: print("slope of E[records]",float(m-prev),"-> 2-2*slope",float(2-2*(m-prev)))
        prev=m
    N2={s:0 for s in T};R2=dict(N2)
    for s in T:
        for t,d in T[s]: N2[t]+=N[s]; R2[t]+=R[s]+d*N[s]
    N,R=N2,R2
# F: Gaetz, arXiv:2104.03264, Cor. 1.5: X_w maximally spherical iff w avoids 21 patterns in S_5
from itertools import combinations
lev=lambda w:isbool(mul(w0({i for i in range(len(w)-1) if inv(w)[i+1]<inv(w)[i]},len(w)),w))
P={p for p in permutations(range(5)) if not lev(p)}
print("S_5 permutations outside Lev_5:",len(P),sorted(''.join(str(x+1) for x in p) for p in P))
def avoids(w):
    for c in combinations(w,5):
        s=sorted(c)
        if tuple(s.index(x) for x in c) in P: return False
    return True
print("Lev_n = avoidance class of these, n=6,7:",[all(lev(w)==avoids(w) for w in permutations(range(n))) for n in (6,7)])
