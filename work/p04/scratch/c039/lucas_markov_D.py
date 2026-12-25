import sys,time
from math import gcd
T0=time.time()
# polys in e1,e2 homogeneous: represent Lucas binomials at x,y : coefficients c_i of x^i y^(d-i). set y=1.
def mul(a,b):
    # big-int kronecker
    if not a or not b: return []
    B=(max(abs(x) for x in a)*max(abs(x) for x in b)*min(len(a),len(b))).bit_length()+2
    A=sum(0 for _ in ()) 
    def pack(p): 
        r=0
        for x in reversed(p): r=(r<<B)+x
        return r
    z=pack(a)*pack(b); out=[];mask=(1<<B)-1
    for _ in range(len(a)+len(b)-1): out.append(z&mask); z>>=B
    return out
from functools import lru_cache
# {n} with e1=1+z,e2=z ; nonneg coefs
def add(a,b):
    n=max(len(a),len(b)); return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(n)]
N=[[],[1]]
def L(n):
    while len(N)<=n: N.append(add(mul([1,1],N[-1]),mul([0,1],N[-2])))
    return N[n]
# binomial recursion: {m+n choose n}= {n+1}*C(m+n-1,m-1... use {a+b}= {b+1}{a}+e2{b}{a-1}
@lru_cache(None)
def C(a,b): # choose(a+b,a)
    if a>b: return C(b,a)
    if a==0: return (1,)
    # {a+b}={b+1}{a}+e2 {b}{a-1}
    r=add(mul(L(b+1),list(C(a-1,b)))if 1 else [], [0]+mul(L(a-1),list(C(a,b-1))) if a>1 else [])
    return tuple(r)
sys.setrecursionlimit(10000)
assert sum(C(1,1))==2, C(1,1)
lim=int(sys.argv[1])
bad=0;cnt=0
for n in range(1,lim+1):
    dv=[a for a in range(1,n+1) if n%a==0]
    lo=[a for a in dv if a*a<=n]
    for i,a in enumerate(lo):
        for b in lo[i+1:]:
            P=C(b,n//b);Q=C(a,n//a)
            d=[p-q for p,q in zip(P,Q)]
            assert len(P)==len(Q)==n+1
            h=n//2
            s=[d[0]]+[d[i]-d[i-1] for i in range(1,h+1)]
            cnt+=1
            if min(s)<0<max(s):
                bad+=1; print("LUCAS CEX",a,n//a,b,n//b,[ (i,x) for i,x in enumerate(s) if x][:4]); 
    if bad>5: break
print("lucas",lim,cnt,bad,time.time()-T0,flush=True)
# D log concavity: spectrum of W(a,b) from meander potentials: eigenvalues P(i)-P(j)  via vertex potentials
def spectrum(a,b):
    n=a+b
    # seaweed a|b over n : top blocks a,b ; bottom n
    adj=[[] for _ in range(n)]
    def arcs(s,l,sg):
        for i in range(l//2):
            u=s+i;v=s+l-1-i
            adj[u].append((v,-sg));adj[v].append((u,sg))   # P(u)-P(v)=sg
    arcs(0,a,1);arcs(a,b,1);arcs(0,n,-1)
    P=[None]*n;P[0]=0;st=[0]
    while st:
        u=st.pop()
        for v,w in adj[u]:
            if P[v] is None: P[v]=P[u]+w; st.append(v)
            else: assert P[v]==P[u]+w
    from collections import Counter
    A=Counter(P[:a]);B=Counter(P[a:])
    S=Counter()
    for X,Y in ((A,A),(B,B),(A,B)):
        for p,x in X.items():
            for q,y in Y.items(): S[p-q]+=x*y
    S[0]-=1
    return S
badD=0;badm=0;c=0
for s in range(2,int(sys.argv[2])+1):
    for a in range(1,s):
        b=s-a
        if gcd(a,b)!=1: continue
        S=spectrum(a,b)
        if not all(S[k]==S[1-k] for k in S):
            print("notsym",a,b,S);raise SystemExit
        lo=min(k for k in S if S[k]); m=[S[k] for k in range(lo,1)]
        d=[m[0]]+[m[i]-m[i-1] for i in range(1,len(m))]
        c+=1
        assert min(d)>0
        if any(d[i]**2<d[i-1]*d[i+1] for i in range(1,len(d)-1)):
            badD+=1
            if badD<8: print("D CEX",a,b,d)
        if any(m[i]**2<m[i-1]*m[i+1] for i in range(1,len(m)-1)): badm+=1
print("D",c,badD,badm,time.time()-T0)
