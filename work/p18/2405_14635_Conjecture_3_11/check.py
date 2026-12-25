"""Brute-force check of the two formulas in writeup.md, over all partitions, straight from Definition 3.4."""
from itertools import combinations_with_replacement as cwr
from collections import Counter
from fractions import Fraction as F
from math import factorial as f
def parts(m,M=None):
    M=M or m
    if m==0: yield (); return
    for a in range(min(m,M),0,-1):
        for r in parts(m-a,a): yield (a,)+r
def W(l):
    p=1
    for c in Counter(l).values(): p*=f(c)
    return p
tested=0
for m in range(1,9):
    for n in range(1,m+6 if m<7 else m+3):
        cnt=Counter()
        for x in cwr(range(1,n+2),m):
            d=max(max(x[j]-(j+1) for j in range(m)),0)
            cnt[tuple(sorted(Counter(x).values(),reverse=True)),d]+=1
        for d in range(0,n-m+2):
            for l in parts(m):
                k=len(l); mult=F(f(m+d+1),f(m+d+1-k)*W(l))
                assert cnt[l,d]==F(m+d*k,m+d)*F(1,m+d+1)*mult
                assert sum(cnt[l,e] for e in range(d+1))==F(d+1,m+d+1)*mult
                tested+=1
print("ok, cases (m,n,d,lambda):",tested)
