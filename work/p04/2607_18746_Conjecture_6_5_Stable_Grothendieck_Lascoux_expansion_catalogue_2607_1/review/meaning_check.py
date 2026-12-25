"""Literal transcription of the Lean definitions (IsLongest, IsGrothendieckFamily.step, IsLascouxFamily,
code, IsStretch), beta kept as a variable (last exponent). Compares with the examples in arXiv:2607.18746."""
import itertools
from functools import lru_cache
def add(f,g,c=1):
    r=dict(f)
    for k,v in g.items():
        t=r.get(k,0)+c*v
        if t: r[k]=t
        else: r.pop(k,None)
    return r
def mulm(f,m): return {tuple(a+b for a,b in zip(k,m)):v for k,v in f.items()}
def dd(f,i):
    r={}
    for k,v in f.items():
        a,b=k[i],k[i+1]; s=1 if a>b else -1; lo,hi=min(a,b),max(a,b)
        for t in range(lo,hi):
            q=list(k); q[i]=t; q[i+1]=lo+hi-1-t; q=tuple(q); r[q]=r.get(q,0)+s*v
    return {k:v for k,v in r.items() if v}
def unit(n,*idx): return tuple(sum(j==t for j in idx) for t in range(n+1))   # slot n = beta
def times(f,n,i,b0):  # f*(1+beta x_{i+1})  (without beta-term if b0)
    return f if b0 else add(f,mulm(f,unit(n,i+1,n)))
def grothOp(f,n,i,b0): return dd(times(f,n,i,b0),i)
def lascOp(f,n,i,b0): return dd(mulm(times(f,n,i,b0),unit(n,i)),i)
def code(w): return tuple(sum(w[j]<w[i] for j in range(i+1,len(w))) for i in range(len(w)))
def from_code(c):
    c=list(c); n=max(c[i]+i+1 for i in range(len(c))); n=max(n,len(c)); c+=[0]*(n-len(c))
    av=list(range(n)); w=tuple(av.pop(x) for x in c); assert code(w)==tuple(c); return w
def groth(w,b0=False,pick=min):
    n=len(w); w=list(w); word=[]
    while True:
        asc=[i for i in range(n-1) if w[i]<w[i+1]]
        if not asc: break
        i=pick(asc); w[i],w[i+1]=w[i+1],w[i]; word.append(i)
    f={tuple(n-1-k for k in range(n))+(0,):1}      # longest
    for i in reversed(word): f=grothOp(f,n,i,b0)  # step: descent at i, G(w s_i)=op(G w)
    return f
@lru_cache(None)
def lasc(a,b0=False,last=False):
    n=len(a); asc=[i for i in range(n-1) if a[i]<a[i+1]]
    if not asc: return {a+(0,):1}
    i=asc[-1] if last else asc[0]; b=list(a); b[i],b[i+1]=b[i+1],b[i]
    return lascOp(lasc(tuple(b),b0,last),n,i,b0)
def pad(a,n): return tuple(a)+(0,)*(n-len(a))
# 1. the recursion does not depend on the chosen descents, and S_n in S_{n+1} is respected
for n in range(1,6):
    for w in itertools.permutations(range(n)):
        g=groth(w); assert g==groth(w,pick=max)
        if n<5:
            g2=groth(w+(n,)); assert g2=={k[:n]+(0,k[n]):v for k,v in g.items()}
for a in itertools.product(range(4),repeat=4): assert lasc(a)==lasc(a,last=True)
print("well-definedness and stability: ok (S_1..S_5; Lascoux {0..3}^4)")
# 2. displayed formula for u=2143
u=(1,0,3,2); assert code(u)==(1,0,1,0)
for N in range(1,6):
    w=from_code([N*x for x in code(u)]); n=len(w); g=groth(w)
    r=lasc(pad((N,0,N),n)); r=add(r,lasc(pad((N+1,0,N-1),n)))
    r=add(r,mulm(lasc(pad((N+1,0,N),n)),unit(n,n)))
    assert g==r; print("2143, N=%d (S_%d): ok"%(N,n))
# 3. beta=0: Example 6.3, u=321654, N=3
N=3; u=(2,1,0,5,4,3); w=from_code([N*x for x in code(u)]); n=len(w)
K=[(2*N,N,0,2*N,N),(2*N,N+1,0,2*N,N-1),(2*N,2*N+1,0,N-1,N),(2*N+1,N,0,2*N-1,N),(2*N+1,N+1,0,2*N-1,N-1),(2*N+2,N,0,2*N-2,N),(2*N+2,N+1,0,2*N-2,N-1),(2*N+2,2*N-1,0,N-1,N)]
r={}
for a in K: r=add(r,lasc(pad(a,n),True))
assert groth(w,True)==r; print("321654, beta=0, N=3 (S_%d): ok"%n)
