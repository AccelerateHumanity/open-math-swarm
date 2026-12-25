"""Checks every step of writeup.md with exact arithmetic. Usage: python3 verify.py"""
from fractions import Fraction as F
from itertools import permutations, combinations_with_replacement as cwr
from math import comb
import random
# --- p_{n,k}: recursion, compared with the definition by permutations
def table(N):
    P=[[[1,0]]]
    for n in range(N):
        prev=P[-1]; new=[]
        for j in range(n+2):
            new.append([sum(prev[k][s-1] for k in range(j) if s>=1 and s-1<=n)+
                        sum(prev[k][s] for k in range(j,n+1) if s<=n) for s in range(n+2)])
        P.append(new)
    return P
N=16; P=table(N); P[0]=[[1]]
for n in range(1,8):
    T=[[0]*(n+1) for _ in range(n+1)]
    for w in permutations(range(n+1)): T[w[0]][sum(w[i]>w[i+1] for i in range(n))]+=1
    assert T==P[n]
g=lambda n,k,s: P[n][k][s] if 0<=s<=n else 0
for n in range(1,N+1):
    for k in range(n+1):
        for s in range(-1,n+3):
            assert g(n,k,s)==g(n,n-k,n-s)
            for l in range(n+1):
                if k<=l: assert g(n,k,s-1)*g(n,l,s)>=g(n,k,s)*g(n,l,s-1)              # Lemma 2
                assert g(n,k,s)*g(n,l,n-s)>=g(n,k,s-1)*g(n,l,n-1-s)                    # Lemma 3
        for m in range(n+3):                                                          # Lemma 1
            assert sum(g(n,k,s)*comb(n+m-s,n) for s in range(m+1))==m**k*(m+1)**(n-k)
# --- irreducible types: degrees
def irr():
    t={}
    for n in range(1,13): t['A%d'%n]=list(range(2,n+2))
    for n in range(2,13): t['B%d'%n]=[2*i for i in range(1,n+1)]
    for n in range(4,13): t['D%d'%n]=sorted([2*i for i in range(1,n)]+[n])
    t.update(H3=[2,6,10],H4=[2,12,20,30],F4=[2,6,8,12],E6=[2,5,6,8,9,12],E7=[2,6,8,10,12,14,18],E8=[2,8,12,14,18,20,24,30])
    for m in (5,7,8,30): t['I%d'%m]=[2,m]
    return t
T=irr()
def hvec(names):
    f=[(F(max(T[a]),d)) for a in names for d in T[a]]; n=len(f)
    def Z(m):
        r=F(1)
        for a in f: r*=a*m+1
        return r
    h=[sum((-1)**i*comb(n+1,i)*Z(s-i) for i in range(s+1)) for s in range(n+1)]
    c=[F(1)]                                   # Z=prod((a-1)m+(m+1)): coefficients c_k
    for a in f:
        c=[(c[k] if k<len(c) else 0)+(a-1)*(c[k-1] if k else 0) for k in range(len(c)+1)]
    assert all(x>=0 for x in c) and c[0]==1 and c[n]==0
    assert h==[sum(c[k]*g(n,k,s) for k in range(n+1)) for s in range(n+1)] if n<=N else True
    assert all(x.denominator==1 for x in h) and h[n]==0 and all(x>0 for x in h[:n])
    return [int(x) for x in h[:n]]
def ok(h):
    r=len(h)-1
    return all(h[i]*h[r-i-1]<=h[i+1]*h[r-i] for i in range(r))
paper=dict(H3=[1,28,21],H4=[1,275,842,232],F4=[1,100,265,66],E6=[1,826,10778,21308,8141,418],
 E7=[1,4152,110958,446776,412764,85800,2431],E8=[1,25071,1295238,9523785,17304775,8733249,1069289,17342])
for k,v in paper.items():
    if hvec([k])!=v: print('differs from paper',k,hvec([k]),v)
for k in T: assert ok(hvec([k])),k
cnt=0
for l in (2,3):
    for names in cwr(sorted(T),l):
        if sum(len(T[a]) for a in names)<=(14 if l==2 else 9): assert ok(hvec(names)),names; cnt+=1
print('all checks passed; reducible groups tested:',cnt)
# --- direct check of the zeta formula from the group itself: S_n, B_n, D_n as signed permutations
def direct(kind,n):
    I=tuple(range(1,n+1)); mul=lambda a,b: tuple((1 if x>0 else -1)*a[abs(x)-1] for x in b)
    def tr(i,j,s): 
        w=list(I); w[i],w[j]=s*(j+1),s*(i+1); return tuple(w)
    R=[tr(i,j,1) for i in range(n) for j in range(i)]
    if kind!='A': R+=[tr(i,j,-1) for i in range(n) for j in range(i)]
    neg=lambda i: tuple(-x if x==i+1 else x for x in I)
    if kind=='B': R+=[neg(i) for i in range(n)]
    simple=[tr(i+1,i,1) for i in range(n-1)]
    if kind=='B': simple.append(neg(0))
    if kind=='D': simple.append(tr(1,0,-1))
    c=I
    for s in simple: c=mul(c,s)
    L={I:0}; fr=[I]
    while fr:
        nx=[]
        for w in fr:
            for t in R:
                u=mul(w,t)
                if u not in L: L[u]=L[w]+1; nx.append(u)
        fr=nx
    def inv(a):
        r=[0]*n
        for i,x in enumerate(a): r[abs(x)-1]=(i+1)*(1 if x>0 else -1)
        return tuple(r)
    NC=[a for a in L if L[a]+L[mul(inv(a),c)]==L[c]]; N_=L[c]
    le=lambda a,b: L[a]+L[mul(inv(a),b)]==L[b]
    up={a:[b for b in NC if a!=b and le(a,b)] for a in NC}
    f=[1]; cur={a:1 for a in NC if a not in (I,c)}       # chains of the proper part
    while cur:
        f.append(sum(cur.values())); nx={}
        for a,v in cur.items():
            for b in up[a]:
                if b!=c: nx[b]=nx.get(b,0)+v
        cur=nx
    d=N_-1; h=[0]*(d+1)
    for i,x in enumerate(f):
        for j in range(d-i+1): h[i+j]+=x*(-1)**j*comb(d-i,j)
    return h
for k,n,t in (('A',4,'A3'),('A',5,'A4'),('B',3,'B3'),('B',4,'B4'),('D',4,'D4'),('D',5,'D5')):
    h=direct(k,n); assert h==hvec([t]),(t,h,hvec([t]))
print('zeta formula agrees with chains counted in the group: A3 A4 B3 B4 D4 D5')
