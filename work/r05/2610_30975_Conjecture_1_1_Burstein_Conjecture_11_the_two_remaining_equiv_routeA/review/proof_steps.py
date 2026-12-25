"""Independent recheck of the proof's lemmas: step lemma, operator relations, recursion."""
import itertools, random, sys
from functools import lru_cache
from collections import Counter
D=sys.argv[1]; random.seed(5)
g=lambda s,j: s[j] if 0<=j<len(s) else 0
def info(T):
    f=[x for L in T for x in L]; return {x:i for i,x in enumerate(f)},{x:i for i,L in enumerate(T) for x in L}
def fits(sys_,s,T):
    p,q=info(T); X=sorted(p)
    if sys_=='A':
        for b,c,d in itertools.combinations(X,3):
            if q[d]<q[c] and p[c]<p[b]: return False
            if any(a<b and p[d]<p[a]<p[c]<p[b] for a in X): return False
        return all(not(q[d]<q[c]) or g(s,q[c]-1)!=0 for c,d in itertools.combinations(X,2))
    for b,c,d in itertools.combinations(X,3):
        if p[d]<p[b] and q[b]<q[c]: return False
        if any(a<b and p[d]<p[b]<p[a]<p[c] for a in X): return False
    return all(not(q[d]<q[c]) or q[c]-q[d]<=g(s,q[d]) for c,d in itertools.combinations(X,2))
def allowed(S,s,i): return (i==0 or s[i-1]!=0) if S=='A' else all(i<=s[m]+m for m in range(i))
def child(S,s,i,kx,ky):
    s=list(s)
    if S=='A': f=[0]*i+([1] if ky else [])+s[i:]
    else: f=list(range(i+1,0,-1))+s[i:] if ky else list(range(i,-1,-1))+s[i+1:]
    return tuple(f if kx else f[1:])
def types(T):
    p,q=info(T); f=[x for L in T for x in L]; r={}
    for x in f:
        k=p[x]; r[x]='M' if all(y<x for y in f[:k]) else 'U' if k and q[f[k-1]]==q[x] and f[k-1]>x else 'D'
    return r
def check_step(T,s):
    v=min(x for L in T for x in L); i=next(j for j,L in enumerate(T) if v in L); L=T[i]; k=L.index(v)
    X,Y=L[:k],L[k+1:]; T2=T[:i]+[Z for Z in(X,Y) if Z]+T[i+1:]; kx,ky=bool(X),bool(Y)
    t=types(T); t2=types(T2)
    assert t[v]==('U' if kx else 'M' if i==0 else 'D') and all(t[x]==t2[x] for x in t2)
    for S in 'AB':
        lhs=fits(S,s,T); assert lhs==(allowed(S,s,i) and fits(S,child(S,s,i,kx,ky),T2)),(S,T,s); C[S,lhs]+=1
C=Counter()
for n in range(1,6):   # exhaustive: all fillings, all states with entries 0..3
    for pi in itertools.permutations(range(1,n+1)):
        for cuts in itertools.product((0,1),repeat=n-1):
            T=[[pi[0]]]
            for x,c in zip(pi[1:],cuts):
                if c: T.append([x])
                else: T[-1].append(x)
            for s in itertools.product(range(4),repeat=len(T)): check_step(T,s)
print('step lemma ok',dict(C)); 
# operators from the step lemma (direct sums), formal sums as Counters
def op(S,t,s):
    r=Counter()
    for i in range(len(s)):
        if allowed(S,s,i):
            if t=='U': ks=(1,)
            elif (t=='M')==(i==0): ks=(0,)
            else: continue
            for kx in ks:
                for ky in(0,1): r[child(S,s,i,kx,ky)]+=1
    return r
def word(S,w,s):
    c=Counter({s:1})
    for t in w:
        d=Counter()
        for a,m in c.items():
            for b,k in op(S,t,a).items(): d[b]+=m*k
        c=d
    return c
def comb(S,s,terms):
    r=Counter()
    for m,w in terms:
        for a,k in word(S,w,s).items(): r[a]+=m*k
    return {a:k for a,k in r.items() if k}
R=[([(1,'UM')],[(1,'U'),(1,'D'),(1,'M')]),([(1,'UDM')],[(1,'UD'),(1,'DD'),(1,'DM'),(1,'M')]),([(1,'UDD')],[(1,'DUD'),(1,'UD'),(-1,'DU')])]
num=0
for l in range(0,6):
    for s in itertools.product(range(5),repeat=l):
        for S in 'AB':
            if S=='B' and any(s[m]>s[m+1]+1 for m in range(l-1)): continue
            for a,b in R: assert comb(S,s,a)==comb(S,s,b),(S,s,a); num+=1
print('relations R1-R3 ok, instances',num)
@lru_cache(None)
def e(w):   # determined by the relations and initial values only
    if 'U' not in w: return int(len(w)>0 and set(w)=={'M'})
    if w[-1]!='M': return 0
    k=w.rfind('U'); x,z=w[:k],w[k+1:]; i=len(z)-len(z.lstrip('D')); y=z[i+1:]
    if i==0: return e(x+'U'+y)+e(x+'D'+y)+e(x+'M'+y)
    if i==1: return e(x+'UD'+y)+e(x+'DD'+y)+e(x+'DM'+y)+e(x+'M'+y)
    r='D'*(i-2)+'M'+y
    return e(x+'DUD'+r)+e(x+'UD'+r)-e(x+'DU'+r)
for n in range(1,10):
    d={a:int(b) for a,b in(l.split() for l in open(f'{D}/w{n}'))}
    assert all(e(''.join(w))==d.get(''.join(w),0) for w in itertools.product('MDU',repeat=n))
    if n<=7:
        for S in 'AB': assert all(word(S,''.join(w),(0,))[()]==d.get(''.join(w),0) for w in itertools.product('MDU',repeat=n))
    print('n',n,'recursion = brute force on all',3**n,'words; total',sum(d.values()))
