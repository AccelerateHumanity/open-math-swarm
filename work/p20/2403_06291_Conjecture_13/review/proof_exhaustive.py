"""Exhaustive check of Proposition 2 / the counting lemma for small k, independent of check.py.

(1) For k = p+s+2 in {2,3,4}: run over ALL k-list assignments to K_p and the (s+2)-side X, up to renaming
colours (a type is a multiset of k nonempty subsets-of-vertices, i.e. a Venn vector). For each, collect the
colour sets of proper colourings of K_p v (independent X). If one has < k colours, every list assignment on
the b-side extends. Otherwise the b-side blocks iff its lists include all those k-sets, so the least blocking
b is the minimum number of colour sets. Expected minimum: T = C(k,p+1) k^(s+1).
(2) Counting lemma with a nonempty forbidden set R, all types including R as a further set."""
import itertools, sys
from math import comb
def venn(sizes):
    n=len(sizes); regs=list(range(1,1<<n)); out=[]
    def rec(i,rem,cur):
        if i==len(regs):
            if not any(rem): yield tuple(cur)
            return
        # prune: a set with leftover needs a later region containing it
        S=regs[i]; m=min(rem[j] for j in range(n) if S>>j&1)
        if any(rem[j] and (1<<n)-1 < S for j in range(n)): return
        for x in range(m+1):
            r=[rem[j]-x*(S>>j&1) for j in range(n)]
            yield from rec(i+1,r,cur+[x])
    # order regions so high-bit sets close early
    regs.sort(key=lambda S:-(S&-S)); regs.reverse()
    last={}
    for i,S in enumerate(regs):
        for j in range(n):
            if S>>j&1: last[j]=i
    def rec2(i,rem,cur):
        for j in range(n):
            if rem[j] and last[j]<i: return
        if i==len(regs): yield cur; return
        S=regs[i]; m=min(rem[j] for j in range(n) if S>>j&1)
        for x in range(m+1):
            yield from rec2(i+1,[rem[j]-x*(S>>j&1) for j in range(n)],cur+((S,x),) if x else cur)
    for v in rec2(0,list(sizes),()):
        lists=[[] for _ in range(n)]; c=0
        for S,x in v:
            for _ in range(x):
                for j in range(n):
                    if S>>j&1: lists[j].append(c)
                c+=1
        yield lists
ok=True
for k in (2,3,4):
    allv=list(venn([k]*k))
    for s in range(0,k-1):
        p=k-2-s; best=None; nb=0
        for L in allv:            # first p lists: K_p; the other s+2: X
            sets=set(); small=False
            for f in itertools.product(*L):
                W=f[:p]; X=set(f[p:])
                if len(set(W))<p or X&set(W): continue
                B=frozenset(f)
                if len(B)<k: small=True; break
                sets.add(B)
            if small: continue
            nb+=1
            if best is None or len(sets)<best: best=len(sets)
        T=comb(k,p+1)*k**(s+1); ok&=best==T
        print(f"k={k} s={s} p={p}: types={len(allv)} unbounded-free types={nb} min={best} T={T}",best==T,flush=True)
# (2) lemma with R
for m,n,k in ((1,1,3),(2,1,3),(1,2,3),(2,1,4),(1,2,4),(3,1,2),(2,2,2),(2,2,3)):
    for t in range(1,k):
        mn=None;cnt=0
        for L in venn([k]*(m+n)+[k-t]):
            if any(set(L[i])&set(L[j]) for i in range(m) for j in range(i)): continue
            R=set(L[-1]); cnt+=1
            c=len({frozenset(f) for f in itertools.product(*[[x for x in l if x not in R] for l in L[:-1]]) if len(set(f))==m+n})
            mn=c if mn is None else min(mn,c)
        bd=k**(m-1)*comb(t,n+1); ok&=mn>=bd
        print(f"lemma m={m} n={n} k={k} t={t}: types={cnt} min={mn} bound={bd}",mn>=bd,flush=True)
print("ALL OK" if ok else "FAIL")
