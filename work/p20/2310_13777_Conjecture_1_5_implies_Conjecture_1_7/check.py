"""Checks the strategy of the write-up by brute force.
A forest is a parent map q on n boxes + d labelled markers; every marker has k children; acyclic.
For every forest and hiding multiset, play the real game against EVERY reveal choice of the hider."""
import itertools, sys
from fractions import Fraction
from math import comb, factorial as F
from collections import Counter
def forests(V, d, owner, r):
    """parent maps V->{None,0..d-1}, |fibre i|=r, acyclic for v->owner[i]"""
    n=len(V); p=[None]*n; cap=[r]*d
    s=n-r*d; out=[]
    def acyc():
        for v in range(n):
            x=v; c=0
            while p[x] is not None:
                x=owner[p[x]]; c+=1
                if c>n: return False
        return True
    def rec(v,free):
        if v==n:
            if acyc(): out.append(tuple(p))
            return
        if free: p[v]=None; rec(v+1,free-1)
        for i in range(d):
            if cap[i]: cap[i]-=1; p[v]=i; rec(v+1,free); cap[i]+=1
        p[v]=None
    rec(0,s); return out
def wins(q,n,d,m):
    ch=[[x for x in range(n+d) if q[x]==i] for i in range(d)]
    order=[];done=set()
    while len(order)<d:
        for i in range(d):
            if i not in done and all(c<n or c-n in done for c in ch[i]): order.append(i);done.add(i)
    def play(t,rep,m):
        if t==d: return True
        i=order[t]; Q={c if c<n else rep[c-n] for c in ch[i]}
        C=[b for b in Q if m[b]>0]
        if not C: return False
        for b in C:
            m2=list(m); m2[b]-=1
            if not play(t+1,{**rep,i:b},m2): return False
        return True
    return play(0,{},m)
for n,d,k in [(1,1,1),(2,2,1),(3,1,2),(3,2,2),(4,2,2),(5,2,2),(5,2,3),(6,2,3),(4,3,2),(5,3,2),(7,3,3) if len(sys.argv)>1 else (3,3,1),(5,4,2)]:
    T=forests(range(n+d),d,[n+i for i in range(d)],k); s=n-d*(k-1)
    assert len(T)*F(s)*F(k)**d==s*F(n+d-1)
    probs=set()
    for c in itertools.combinations_with_replacement(range(n),d):
        if list(c)!=sorted(c): continue
        cc=Counter(c); m=[cc[b] for b in range(n)]
        if m!=sorted(m,reverse=True): continue   # symmetry under relabelling boxes
        N=len(forests(range(n),d,list(c),k-1))
        assert N*F(s)*F(k-1)**d==s*F(n-1)
        w=sum(wins(q,n,d,m) for q in T); assert w==F(d)*N
        probs.add(Fraction(w,len(T)))
    print((n,d,k),len(T),probs,Fraction(k**d,comb(n+d-1,d)),probs=={Fraction(k**d,comb(n+d-1,d))},flush=True)
