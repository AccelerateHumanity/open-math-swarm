"""Checks of every step of the write-up (arXiv:2503.23661, Conj. 4.1)."""
import itertools, sys
from functools import lru_cache
from math import comb
from collections import Counter
sys.setrecursionlimit(100000)

def brute(mu):                       # Definition 2.1/2.2 literally
    n=len(mu)+1; tot=0
    for s in itertools.permutations(range(n)):
        ok=all((s[i]>s[i+1])==((mu[i]=='M')==(i%2==0)) for i in range(n-1))
        if not ok: continue
        for i in range(n-1):
            for j in range(i%2,n-1,2):
                if i==j: continue
                a,b,c,d=s[i],s[j],s[i+1],s[j+1]
                if a<b<c<d or b<c<d<a or c<d<a<b or d<a<b<c: ok=False;break
            if not ok: break
        tot+=ok
    return tot

def insert_count(mu):                # face-by-face insertion (Lemma 2.1), faster
    def ok(l,i,x):                   # may face i+1 go into gap x of l?
        pos={f:j for j,f in enumerate(l)}
        s=lambda f: pos[f] if pos[f]<x else pos[f]+1
        a,b=sorted((s(i),x))
        for j in range(i%2,i,2):
            if (a<s(j)<b)!=(a<s(j+1)<b): return False
        return True
    layer=[(0,)]
    for i,ch in enumerate(mu):
        left=(ch=='M')==(i%2==0); new=[]
        for l in layer:
            p=l.index(i)
            for x in (range(0,p+1) if left else range(p+1,len(l)+1)):
                if ok(l,i,x): new.append(l[:x]+(i+1,)+l[x:])
        layer=new
    return len(layer)

def word(mu):                        # cyclic corner word: tip, L side, tip, R side
    L=''.join('+' if c=='M' else '-' for c in mu)
    R=''.join('-' if c=='M' else '+' for c in reversed(mu))
    return '+'+L+'+'+R

@lru_cache(None)
def sub(w,used):                     # corners w[0..] of one vertex, one '-' in total still needed iff not used
    # w = first corner, then (child, corner)*
    if not w: return 0
    if w[0]=='-':
        if used: return 0
        used=True
    if len(w)==1: return 1 if used else 0
    return sum(sub(w[1:j],False)*sub(w[j:],used) for j in range(2,len(w),2))
def tree_count(mu):
    w=word(mu); N=len(w)
    return sum(sub(w[i:j],True)*sub(w[j:]+w[:i],True) for i in range(N) for j in range(i+1,N,2))

def gen(w,off,used):                 # all rooted trees: list of (vertex=(corners,children))
    if not w: return
    if w[0]=='-':
        if used: return
        used=True
    if len(w)==1:
        if used: yield ((off,),())
        return
    for j in range(2,len(w),2):
        if not (sub(w[1:j],False) and sub(w[j:],used)): continue
        for c in gen(w[1:j],off+1,False):
            for (cs,ch) in gen(w[j:],off+j,used):
                yield ((off,)+cs,(c,)+ch)

def analyse(mu,runs):                # classify special components
    w=word(mu); N=len(w)
    # run borders: steps t -> t+1 with sign change
    bord=[t for t in range(N) if w[t]!=w[(t+1)%N]]
    out=Counter()
    for i in range(N):
        for j in range(i+1,N,2):
            if not (sub(w[i:j],True) and sub(w[j:]+w[:i],True)): continue
            for A in gen(w[i:j],i,True):
                for B in gen(w[j:]+w[:i],j,True):
                    vert=[];adj=[]
                    def add(t):
                        v=len(vert); vert.append([c%N for c in t[0]]); adj.append(set())
                        for c in t[1]:
                            u=add(c); adj[v].add(u); adj[u].add(v)
                        return v
                    a=add(A); b=add(B); adj[a].add(b); adj[b].add(a)
                    at={c:v for v,cs in enumerate(vert) for c in cs}
                    assert len(at)==N and all(len(adj[v])==len(vert[v]) for v in range(len(vert)))
                    sp={a,b}|{v for v in range(len(vert)) if len(adj[v])!=2}
                    for t in bord: sp|={at[t],at[(t+1)%N]}
                    seen=set(); f0=0; shape=[]
                    for v in sp:
                        if v in seen: continue
                        comp={v}; st=[v]
                        while st:
                            x=st.pop()
                            for y in adj[x]:
                                if y in sp and y not in comp: comp.add(y); st.append(y)
                        seen|=comp
                        d=sum(1 for x in comp for y in adj[x] if y not in sp)
                        be=sum(1 for t in bord if at[t] in comp)
                        shape.append((len(comp),d,be,a in comp)); f0+=be==0
                    out[f0]+=1
                    if f0==runs:
                        want=sorted([(2,1,1,False)]*(2*runs)+[(2,4,0,False)]*(runs-1)+[(3,2,0,True)])
                        assert sorted(shape)==want,(mu,shape)
    return dict(out)

def S(m,k): return ''.join(('M' if i%2==0 else 'V')*k for i in range(m))
def pairings(w):
    @lru_cache(None)
    def f(w):
        if not w: return 1
        return sum(f(w[1:j])*f(w[j+1:]) for j in range(1,len(w),2) if w[j]!=w[0])
    return f(w)
def predicted(m,k):
    """number of foldings of top type, from the classification: sum over quadrangulations Q of the
    2m-gon, chain lengths >=1, position of the dangling infinity edge."""
    w=word(S(m,k)); N=len(w)
    st=next(t for t in range(N) if w[t]!=w[t-1]); w=w[st:]+w[:st]
    runs=[(g,len(list(h))) for g,h in itertools.groupby(w)]; R=len(runs); assert R==2*m
    @lru_cache(None)
    def quads(a,b):                  # quadrangulations of polygon a..b: list of edge lists (without edge ab)
        if b==a+1: return [((),())]
        res=[]
        for c in range(a+1,b,2):
            for d in range(c+1,b,2):
                for x in quads(a,c):
                    for y in quads(c,d):
                        for z in quads(d,b):
                            res.append((((a,c),(c,d),(d,b))+x[0]+y[0]+z[0],((a,c,d,b),)+x[1]+y[1]+z[1]))
        return res
    tot=0
    for E,F in quads(0,R-1):
        E=((0,R-1),)+E
        need=[r[1]-(2*2 if r[0]=='-' else 1*2) for r in runs]     # each run has two borders
        for f in F:
            for v in f: need[v]-=1 if runs[v][0]=='-' else 2
        # solve by recursion over edges
        def sols(i,nd):
            if i==len(E):
                if not any(nd): yield ()
                return
            a,b=E[i]
            last_a=all(a not in e for e in E[i+1:]); last_b=all(b not in e for e in E[i+1:])
            lo,hi=0,min(nd[a],nd[b])
            if last_a: lo=hi=nd[a]
            if last_b:
                if last_a and nd[a]!=nd[b]: return
                lo=hi=nd[b]
            if lo>min(nd[a],nd[b]): return
            for x in range(lo,hi+1):
                n2=list(nd); n2[a]-=x; n2[b]-=x
                for r in sols(i+1,n2): yield (x,)+r
        for ei,e in enumerate(E):     # chain ei carries infinity: 5 plus corners, 1 minus corner
            nd=list(need)
            for v in e: nd[v]-=1 if runs[v][0]=='-' else 5
            if min(nd)<0: continue
            for l in sols(0,nd):
                if all(x>=1 for j,x in enumerate(l) if j!=ei): tot+=max(l[ei]-1,0)
    return tot
if __name__=='__main__':
    for n in range(1,8):
        for t in itertools.product('MV',repeat=n-1):
            mu=''.join(t); assert brute(mu)==insert_count(mu)==tree_count(mu),(mu,brute(mu),tree_count(mu))
    print('brute = insertion = tree model for all assignments, n<=7')
    for n in (8,9,10,11):
        for t in itertools.product('MV',repeat=n-1):
            mu=''.join(t); assert insert_count(mu)==tree_count(mu)
    print('insertion = tree model for all assignments, 8<=n<=11')
    for m in range(1,5):
        for k in range(1,6):
            assert pairings(('p'*k+'q'*k)*m)==comb((k+1)*m,m)//(k*m+1)
    print('Fuss-Catalan ok')
    for m,K in ((1,12),(2,18),(3,14)):
        for k in range(1,K+1):
            sub.cache_clear()
            r=analyse(S(m,k),m); c=sum(r.values()); assert max(r)<=m and c==tree_count(S(m,k))
            if m>1: assert r.get(m,0)==predicted(m,k),(r,predicted(m,k))
            print(m,k,'c=',c,'by dimension',dict(sorted(r.items())),'C((k+1)m,m)=',comb((k+1)*m,m),flush=True)
    for m,ks in ((2,(50,100,200)),(3,(20,40,80))):
        for k in ks: print('top-type count / (m^m/m!) k^m, m=',m,'k=',k,predicted(m,k)*{2:1,3:2}[m]/({2:2,3:9}[m]*k**m),flush=True)
