# Independent check of every step of the proof: state shape, condition (C), labels, recursion, series identities.
import sys
from itertools import combinations
def pat(w,adj):
    n=len(w)
    return any(w[c]<w[a]<w[b] for a in range(n) for b in ([a+1] if adj else range(a+1,n)) for c in range(b+1,n))
def run(t):
    out,s=[],[]
    for x in t:
        while s and pat([x]+s,True): out.append(s.pop(0))
        s=[x]+s
    return out,s
ins=lambda x,t: tuple(v+(v>=x) for v in t)+(x,)
def good(t): o,s=run(t); return not pat(o+s,False)
def state(t):
    o,s=run(t); i=s.index(0); return o,s[:i],s[i+1:]
def act(t):
    o,D,R=state(t); N=len(t)
    return {x for x in range(1,N+1) if all(x<=a for a in o) and not any(a<x<=c for c,a in combinations(R,2))}
def label(t):
    o,D,R=state(t); assert (o+D)==sorted(o+D,reverse=True)
    A=act(t); L=[]
    for d in D: L.append(len([z for z in A if z>d])); A={z for z in A if z<d or z==d}
    return tuple(L+[len(A)])
def kids(l):
    r=[(1+l[0],)]
    for i,g in enumerate(l): r+=[(g+1-j,j)+l[i+1:] for j in range(1,g+1)]
    return r
lev=[(0,)]; assert label((0,))==(1,)
for n in range(1,9):
    print(n,len(lev),flush=True); nxt=[]
    for t in lev:
        g=[x for x in range(n+1) if good(ins(x,t))]
        assert set(g)=={0}|act(t); assert label(ins(0,t))==kids(label(t))[0]
        assert sorted(label(ins(x,t)) for x in g)==sorted(kids(label(t)))
        nxt+=[ins(x,t) for x in g]
    if n<8: lev=nxt
# series: V(l)=1+z*sum V(children), with e,U from their closed definitions, truncated in z
K=9; M=K+12
from functools import lru_cache
S=[1]
for n in range(K+2): S.append(S[n]+sum(S[i]*S[n-i] for i in range(n+1)))
mul=lambda a,b:[sum(a[i]*b[k-i] for i in range(k+1)) for k in range(K+1)]
z=lambda a:[0]+a[:K]
add=lambda *a:[sum(c) for c in zip(*a)]
neg=lambda a:[-c for c in a]
one=[1]+[0]*K; zero=[0]*(K+1)
def ymul(A,B):
    r=[]
    for g in range(M):
        s=zero
        for i in range(g+1): s=add(s,mul(A[i],B[g-i]))
        r.append(s)
    return r
E=[one]*M
for _ in range(K+1): E=[add(one,z(c)) for c in ymul(E,E)]
F=z(S[:K+1]); Yone=[one]+[zero]*(M-1)
P=[add(z(c),(add(z(one),F) if g==0 else zero)) for g,c in enumerate(E)] # z+F+zE
inv=Yone
for _ in range(K+1): inv=[add(a,b) for a,b in zip(Yone,ymul(P,inv))]
G=ymul(E,[add(a,z(b)) for a,b in zip(Yone,inv)])
assert G[0]==S[:K+1]
U=lambda g:G[g-1] if g else add(one,F)
e=lambda g:E[g-1] if g else one
def W(l): return zero if not l else add(U(l[0]),neg(one),neg(z(U(l[0]+1))),mul(e(l[0]),W(l[1:])))
V=lambda l:add(one,z(U(1+l[0])),W(l))
import itertools
for r in range(1,4):
    for l in itertools.product(range(5),repeat=r): assert V(l)==add(one,z(add(*[V(c) for c in kids(l)],zero)))
@lru_cache(None)
def f(k,l): return 1 if k==0 else sum(f(k-1,c) for c in kids(l))
assert V((1,))==S[:K+1]; print([f(k,(1,)) for k in range(14)])
print("all steps verified")
