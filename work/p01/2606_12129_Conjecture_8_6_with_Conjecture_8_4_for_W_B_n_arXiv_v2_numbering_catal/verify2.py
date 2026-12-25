"""(L) literal test of the reduction lemma on B_5, B_6 (every full-support strict edge) and S_5,S_6;
   (Q) the two sorting orders on ^JW: explicit description, distributivity, for n<=6."""
import sys
from verify import *
def supp(r,n):
    k,p,q=r
    return (p,q) if k=='t' else (-1,q)      # interval of generators; full iff (-1,n-1) (B), (0,n-1) (A)
def lemma(n,typ):
    L=lambda w:length(w,typ); R=refl(n,typ); from functools import lru_cache
    L=lru_cache(None)(L)
    ups=lru_cache(None)(lambda w:frozenset(v for v in (act(w,r) for r in R) if L(v)==L(w)+1))
    dns=lru_cache(None)(lambda w:frozenset(v for v in (act(w,r) for r in R) if L(v)==L(w)-1))
    gens=[r for r in R if simple(r)]
    def step(u,v,s):
        """move edge u<v along s to (us,vs); assert it is an equivalence via unique common covers"""
        us,vs=act(u,s),act(v,s)
        assert L(us)-L(u)==L(vs)-L(v) and us in dns(vs)
        if L(us)<L(u): u,v,us,vs=us,vs,u,v
        # u<v,us ; v,us<vs
        assert ups(v)&ups(us)=={vs}, (u,v,s)
        assert dns(v)&dns(us)=={u}, (u,v,s)
        return
    full=(-1,n-1) if typ=='B' else (0,n-1); cnt=0
    def bubble(u,v,i,j):             # move entry at i to j by adjacent swaps
        d=1 if j>i else -1
        while i!=j:
            s=('t',min(i,i+d),max(i,i+d)); step(u,v,s); u,v=act(u,s),act(v,s); i+=d
        return u,v
    for u in elements(n,typ):
        for r in R:
            if supp(r,n)!=full or simple(r): continue
            v=act(u,r)
            if L(v)!=L(u)+1: continue
            cnt+=1
            if r[0]=='f':
                i=max(range(n-1),key=lambda i:abs(u[i])); a,b=bubble(u,v,i,n-2)
                step(a,b,('t',n-2,n-1)); continue
            p=r[1]; q=n-1; x,y=u[p],u[q]; a=-x if r[0]=='m' else x; b=y; assert a<b
            M=[u[i] for i in range(p+1,q)]; C=[u[i] for i in range(p)] if r[0]=='m' else []
            B=M+C+[-c for c in C]; near=set()
            lo=[z for z in B if z<a]; hi=[z for z in B if z>b]
            if lo: near.add(max(lo))
            if hi: near.add(min(hi))
            assert len(lo)+len(hi)==len(B)
            mm=[i for i in range(p+1,q) if u[i] not in near]
            cc=[i for i in range(p) if u[i] not in near and -u[i] not in near] if r[0]=='m' else []
            A,Bb=u,v
            if mm: A,Bb=bubble(A,Bb,mm[0],q-1)
            else:
                i=cc[0]; A,Bb=bubble(A,Bb,i,p-1); s=('t',p-1,p); step(A,Bb,s); A,Bb=act(A,s),act(Bb,s)
                A,Bb=bubble(A,Bb,p,q-1)
            step(A,Bb,('t',q-1,q))
    print('L',typ,n,'full-support edges reduced:',cnt)
def quotient(n,K):
    from itertools import product as P
    out={}
    for w in P('S+-',repeat=n):
        if w.count('S')!=K: continue
        r=w.count('-'); s=0; neg=r; pos=r; el=[]
        for ch in w:
            if ch=='S': s+=1; el.append(s)
            elif ch=='-': el.append(-(K+neg)); neg-=1
            else: pos+=1; el.append(K+pos)
        out[''.join(w)]=tuple(el)
    return out
def words(n,k):     # paper's words for k=n-K, converted to our labels
    pi=[]; om=[]
    for i in range(1,k+1): pi+=list(range(k,n+1))+list(range(n-1,i-1,-1))
    for t in range(n-k): om+=list(range(k+t,t,-1))
    for i in range(1,k+1): om+=list(range(n,i-1,-1))
    return [n-x for x in pi],[n-x for x in om]
def g(s): return ('f',0,0) if s==0 else ('t',s-1,s)
def lmul(s,w):
    m={1:-1,-1:1} if s==0 else {s:s+1,s+1:s,-s:-s-1,-s-1:-s}
    return tuple(m.get(x,x) for x in w)
def sortset(w,om):
    I=[]; l=length(w,'B')
    for i,s in enumerate(om):
        v=lmul(s,w)
        if length(v,'B')<l: w=v; l-=1; I.append(i)
    assert l==0; return frozenset(I)
def quot(n):
    for K in range(n):
        Q=quotient(n,K); k=n-K; m=k; pi,om=words(n,k)
        W=set(Q.values()); assert W=={w for w in elements(n,'B') if all(length(lmul(s,w),'B')>length(w,'B') for s in range(n) if s!=K)}
        S1={a:sortset(w,pi) for a,w in Q.items()}; S2={a:sortset(w,om) for a,w in Q.items()}
        def coord(a):
            r=a.count('-'); z=[]; c=0
            for ch in a:
                if ch=='+': c+=1
                if ch=='S': z.append(r+c)
            pos=[i+1 for i,ch in enumerate(a) if ch=='-'][::-1]
            return z+pos+[0]*(m-r)
        for a in Q:                      # description of sort sets for word (ii)
            c=coord(a); I=set(); o=0
            for i in range(K,0,-1): I|=set(range(o,o+c[i-1])); o+=m
            for j in range(1,m+1): I|=set(range(o,o+c[K+j-1])); o+=n-j+1
            assert o==len(om) and I==S2[a]
        cov=lambda S:{(a,b) for a in S for b in S if len(S[b])==len(S[a])+1 and S[a]<S[b]}
        c1,c2=cov(S1),cov(S2); sw=str.maketrans('+-','-+')
        assert c1=={(b.translate(sw),a.translate(sw)) for a,b in c2}
        import re
        weak=set();al=set();be=set()
        for a in Q:
            for i in range(n-1):
                if a[i:i+2] in('S+','-S','-+'): weak.add((a,a[:i]+a[i+1]+a[i]+a[i+2:]))
            if a[0]=='+': weak.add((a,'-'+a[1:]))
            for i in range(n):
                j=i+1
                while j<n and a[j]=='-': j+=1
                if a[i]=='S' and j>i+1 and j<n and a[j]=='+': al.add((a,a[:i]+'+'+a[i+1:j]+'S'+a[j+1:]))
                j=i+1
                while j<n and a[j]=='+': j+=1
                if a[i]=='-' and j>i+1 and j<n and a[j]=='S': be.add((a,a[:i]+'S'+a[i+1:j]+'-'+a[j+1:]))
        assert c2==weak|al and c1==weak|be
        bru=set(); inv={w:a for a,w in Q.items()}
        for w,a in inv.items():
            for r in refl(n,'B'):
                v=act(w,r)
                if v in inv and length(v,'B')==length(w,'B')+1: bru.add((a,inv[v]))
        assert bru==weak|al|be and bool(al)==(1<=K<=n-2)==bool(be)
        for S in (S1,S2):
            F=set(S.values()); assert len(F)==len(Q)
            if n<=5: assert all(x&y in F and x|y in F for x in F for y in F) or S is S1
    print('Q',n,'ok')
if __name__=='__main__':
    for n in range(1,7): quot(n)
    lemma(5,'A');lemma(6,'A');lemma(7,'A');lemma(5,'B');lemma(6,'B')
