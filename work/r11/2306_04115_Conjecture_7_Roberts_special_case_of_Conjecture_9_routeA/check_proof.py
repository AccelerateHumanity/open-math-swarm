# numerical test of every step of the proof on random families of k-sets
import random, itertools
from math import comb
from fractions import Fraction as Q
from collections import Counter
def T(k,j): return sum(comb(k+j,i) for i in range(j+1))
random.seed(5); tests=0
for _ in range(4000):
    v=random.randint(2,8); k=random.randint(1,v)
    S=[sum(1<<i for i in c) for c in itertools.combinations(range(v),k)]
    N=random.randint(1,len(S)); G=random.sample(S,N)
    V=0
    for g in G: V|=g
    B=[V&~g for g in G]                       # complements in the support
    D=set(B)
    while True:
        E=D|{a&b for a in D for b in B}
        if E==D: break
        D=E
    un={0}
    for g in G: un|={u|g for u in un}
    assert len(un)-1==len(D)
    basis={}
    for X in range(1<<v):                     # increasing X = increasing weight sum 2^x
        if X&~V: continue
        c=V; inb=False
        for b in B:
            if X&~b==0: c&=b; inb=True
        if inb and c not in basis: basis[c]=X
    assert set(basis)==D
    Delta=set(basis.values()); assert len(Delta)==len(D)
    for X in Delta:
        for i in range(v):
            if X>>i&1: assert X^(1<<i) in Delta
    F=[basis[b] for b in B]
    for i,x in enumerate(F):
        for j,b in enumerate(B): assert (x&~b==0)==(i==j)
        assert not any(y!=x and x&~y==0 for y in Delta)
    f=Counter(bin(x).count('1') for x in F); g=Counter(bin(x).count('1') for x in Delta)
    assert sum(Q(1,comb(k+j,j))*c for j,c in f.items())<=1
    for i in range(v+1): assert g[i]>=sum(Q(c*comb(k+j,i),comb(k+j,j)) for j,c in f.items() if j>=i)
    s=0
    while comb(k+s+1,k)<=N: s+=1
    assert len(D)>=T(k,s); tests+=1
print("ok",tests)
