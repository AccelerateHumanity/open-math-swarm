"""Independent check of the definitions in solution.lean against the paper.
1. FS(u,v) from the ORIGINAL definition (support of the Schubert product) vs formula (1.2), all Boolean pairs n<=4 (and all pairs of S_3).
2. |B_n| = F_{2n-1}.
3. Uniform sampling of B_n with the actual permutations, FS by (1.2)."""
import random, math, itertools, sys
from functools import lru_cache
def trim(w):
    w=list(w)
    while len(w)>1 and w[-1]==len(w): w.pop()
    return tuple(w)
def inv(w): return sum(w[i]>w[j] for i in range(len(w)) for j in range(i+1,len(w)))
@lru_cache(None)
def schub(w):            # transition formula; polynomial = dict exponent tuple (trailing zeros cut) -> coeff
    w=trim(w)
    if len(w)==1: return {():1}
    r=max(i for i in range(len(w)-1) if w[i]>w[i+1])
    s=max(j for j in range(r+1,len(w)) if w[j]<w[r])
    v=list(w); v[r],v[s]=v[s],v[r]; v=tuple(v); l=inv(w)
    P={}
    for e,c in schub(trim(v)).items():
        e=list(e)+[0]*(r+1-len(e)); e[r]+=1; P[tuple(e)]=P.get(tuple(e),0)+c
    for i in range(r):
        t=list(v); t[i],t[r]=t[r],t[i]
        if inv(t)==l:
            for e,c in schub(trim(t)).items(): P[e]=P.get(e,0)+c
    return P
def from_code(c):
    n=max([i+1+x for i,x in enumerate(c)]+[1]); rest=list(range(1,n+1)); c=list(c)+[0]*(n-len(c))
    return trim([rest.pop(x) for x in c])
def FSgeom(u,v):
    P={}
    for a,x in schub(u).items():
        for b,y in schub(v).items():
            m=max(len(a),len(b)); e=[(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(m)]
            while e and e[-1]==0: e.pop()
            P[tuple(e)]=P.get(tuple(e),0)+x*y
    N=1
    while P:
        L=max(map(len,P)); e=max(P,key=lambda t:tuple(reversed(t+(0,)*(L-len(t)))))  # reverse-lex leading term = code
        c=P[e]; w=from_code(e); assert c>0; N=max(N,len(w))
        for f,d in schub(w).items():
            P[f]=P.get(f,0)-c*d
            if P[f]==0: del P[f]
    return N
def lam(w):               # Lambda_1..Lambda_{len+1}
    m=0;x=[]
    for a in w: x.append(int(a<m)); m=max(m,a)
    L=[0]*(len(w)+2)
    for j in range(len(w),0,-1): L[j]=L[j+1]+x[j-1]
    return L
def FS(u,v):
    Lu,Lv=lam(u),lam(v); m=max(len(trim(u)),len(trim(v))); g=lambda L,i:L[i] if i<len(L) else 0
    return max(g(Lu,i)+g(Lv,i)+i-1 for i in range(1,m+2))
def B(n):
    S=set()
    for k in range(n):
        for l in itertools.permutations(range(1,n),k):
            w=list(range(1,n+1))
            for i in l: w[i-1],w[i]=w[i],w[i-1]
            S.add(tuple(w))
    return S
F=[0,1]
for _ in range(30): F.append(F[-1]+F[-2])
for n in range(1,8): assert len(B(n))==F[2*n-1]
print("|B_n|=F_{2n-1} for n<=7 ok")
fam=[("S_3",list(itertools.permutations((1,2,3))))]+[(f"B_{n}",B(n)) for n in range(1,5)]
for name,X in fam:
    bad=0;t=0
    for u in X:
        for v in X: t+=1; bad+= FSgeom(trim(u),trim(v))!=FS(u,v)
    print(name,"pairs",t,"mismatches geometric def vs (1.2):",bad)
def sampler(n):
    c=[None,[1,1]]        # c[k][p] = number of completions with k-1 further steps
    for _ in range(n-1): a=c[-1]; c.append([a[0]+a[1],a[0]+2*a[1]])
    assert c[n][0]==( F[2*n-1] if 2*n-1<len(F) else c[n][0])
    def go():
        w=list(range(1,n+1)); p=0
        for k in range(1,n):   # w in S_k uniform-extendable, add s_k
            a=c[n-k]; o=[(0,a[0]),(1,a[1])]+([(2,a[1])] if p else [])
            x=random.randrange(sum(z for _,z in o))
            for t,z in o:
                if x<z: break
                x-=z
            if t==1: i=w.index(k); w[i]=k+1; w[k]=k         # left mult s_k
            if t==2: w[k-1],w[k]=w[k],w[k-1]                 # right mult
            p=int(w[k]!=k+1)
        return tuple(w)
    return go
random.seed(1)
from collections import Counter
C=Counter(sampler(4)() for _ in range(26000)); print("sampler n=4: support",set(C)==B(4),"min/max count (expect 2000)",min(C.values()),max(C.values()))
for n,T in((100,40000),(400,20000)):
    go=sampler(n); x=[FS(go(),go())-n for _ in range(T)]; m=sum(x)/T; sd=(sum((y-m)**2 for y in x)/T/T)**.5
    print("n",n,"samples",T,"mean FS-n",round(m,4),"+-",round(sd,4),flush=True)
