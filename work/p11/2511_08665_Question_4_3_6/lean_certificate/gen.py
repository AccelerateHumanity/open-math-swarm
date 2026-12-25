import sys
from fractions import Fraction as F
from itertools import product
from math import gcd
def load(fn):
    best=None;cur=None
    for L in open(fn):
        t=L.split()
        if L.startswith('n='):
            cur={'n':int(t[0][2:]),'cost':int(t[2]),'E':[tuple(map(int,e.split('-'))) for e in t[5:]],'H':{}}
        elif t and t[0]=='H': cur['H'].setdefault(int(t[1]),[]).append([int(x) for x in t[3:]])
        elif t and t[0]=='END': best=cur
    return best
def parts(rem,mx):
    if rem==0: return [[]]
    r=[]
    for i in range(1,min(rem,mx)+1): r+=[[i]+p for p in parts(rem-i,i)]
    return r
def homs(n,k,offs,h,cs):
    d=dict.fromkeys(cs,0); 
    def rec(v,l,s):
        if v==n: d[sum(16**l.count(w) for w in range(k))]+=1; return
        for w in range(k):
            if all(h[w]>>l[o]&1 for o in offs[v]):
                if w in l:
                    if s: rec(v+1,[w]+l,s-1)
                else: rec(v+1,[w]+l,s)
    rec(0,[],n-k); return [d[c] for c in cs]
def inv(D):
    p=len(D); A=[[F(x) for x in D[i]]+[F(i==j) for j in range(p)] for i in range(p)]
    for c in range(p):
        r=next(i for i in range(c,p) if A[i][c]); A[c],A[r]=A[r],A[c]
        f=A[c][c]; A[c]=[x/f for x in A[c]]
        for i in range(p):
            if i!=c and A[i][c]: f=A[i][c]; A[i]=[x-f*y for x,y in zip(A[i],A[c])]
    I=[r[p:] for r in A]; de=1
    for r in I:
        for x in r: de=de*x.denominator//gcd(de,x.denominator)
    return de,[[int(x*de) for x in r] for r in I]
def data(fn):
    b=load(fn); n=b['n']; offs=[[] for _ in range(n)]
    for u,v in b['E']: offs[v].append(v-1-u)
    out={}
    for k in range(1,n+1):
        ps=[p for p in parts(n,n) if len(p)==k]; cs=[sum(16**x for x in p) for p in ps]
        rows=[]
        for h in b['H'][k]:
            rows.append((sum(1<<(16*w+x) for w in range(k) for x in range(k) if h[w]>>x&1),homs(n,k,offs,h,cs)))
        de,A=inv([r[1] for r in rows]) # A*D=de I ; A[l0][mu]
        out[k]=(ps,rows,de,A)
    return n,offs,out,b['cost']
