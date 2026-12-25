# Independent referee check: exact B (Cramer over Q), r via integer echelon form of truncated ideal
import random
from fractions import Fraction
from math import gcd
from functools import reduce

def polmul_shift(c, s, L):  # c: coeffs low->high, shifted by s, length L
    v=[0]*L
    for i,a in enumerate(c): v[i+s]=a
    return v

def sylv_solve(f,g):
    m=len(f)-1; n=len(g)-1; L=m+n
    cols=[polmul_shift(f,i,L) for i in range(n)]+[polmul_shift(g,j,L) for j in range(m)]
    A=[[Fraction(cols[c][r]) for c in range(L)]+[Fraction(1 if r==0 else 0)] for r in range(L)]
    for c in range(L):
        p=next((r for r in range(c,L) if A[r][c]!=0),None)
        if p is None: return None
        A[c],A[p]=A[p],A[c]
        for r in range(L):
            if r!=c and A[r][c]!=0:
                t=A[r][c]/A[c][c]; A[r]=[a-t*b for a,b in zip(A[r],A[c])]
    sol=[A[r][L]/A[r][r] for r in range(L)]
    return reduce(lambda a,b:a*b//gcd(a,b),[s.denominator for s in sol],1)

def det(M):
    M=[[Fraction(a) for a in row] for row in M]; n=len(M); d=Fraction(1)
    for c in range(n):
        p=next((r for r in range(c,n) if M[r][c]!=0),None)
        if p is None: return 0
        if p!=c: M[c],M[p]=M[p],M[c]; d=-d
        d*=M[c][c]
        for r in range(c+1,n):
            t=M[r][c]/M[c][c]; M[r]=[a-t*b for a,b in zip(M[r],M[c])]
    return int(d)

def res(f,g):
    m=len(f)-1; n=len(g)-1; L=m+n
    rows=[polmul_shift(f,i,L) for i in range(n)]+[polmul_shift(g,j,L) for j in range(m)]
    return det(rows)

def rK(f,g,K):
    m=len(f)-1; n=len(g)-1; L=m+n+K
    rows=[polmul_shift(f,i,L)[::-1] for i in range(n+K)]+[polmul_shift(g,j,L)[::-1] for j in range(m+K)]
    # integer echelon, columns high degree -> constant
    piv_r=0
    for c in range(L):
        while True:
            nz=[r for r in range(piv_r,len(rows)) if rows[r][c]!=0]
            if not nz: break
            p=min(nz,key=lambda r:abs(rows[r][c]))
            rows[piv_r],rows[p]=rows[p],rows[piv_r]
            done=True
            for r in range(piv_r+1,len(rows)):
                if rows[r][c]:
                    q=rows[r][c]//rows[piv_r][c]
                    rows[r]=[a-q*b for a,b in zip(rows[r],rows[piv_r])]
                    if rows[r][c]: done=False
            if done: piv_r+=1; break
        if c==L-1:
            return abs(rows[piv_r-1][c]) if piv_r>0 and all(x==0 for x in rows[piv_r-1][:c]) else 0
def r_of(f,g,Kmax=8):
    best=0
    for K in range(0,Kmax+1):
        best=gcd(best,rK(f,g,K))
    return best
def v(a,l=2):
    a=abs(a);k=0
    while a%l==0:a//=l;k+=1
    return k

random.seed(7)
# 1) Lemma A + r|B on random pairs
cnt=0
for t in range(400):
    m=random.randint(1,3);n=random.randint(1,3);H=6
    f=[random.randint(-H,H) for _ in range(m)]+[random.randint(1,H)]
    g=[random.randint(-H,H) for _ in range(n)]+[random.randint(1,H)]
    R=res(f,g)
    if R==0: continue
    B=sylv_solve(f,g); r=r_of(f,g)
    assert B%r==0 and R%B==0, (f,g,B,r,R)
    d=gcd(f[-1],g[-1])
    for l in [2,3,5,7,11,13]:
        if d%l: assert v(B,l)==v(r,l),(f,g,B,r,l)
    cnt+=1
print("random pairs checked",cnt)
# 2) perturbations of families
bad=0
for t in range(200):
    m=random.randint(1,3);n=random.randint(m,3);k=m+n+2
    # family b
    N=2*n+1
    f=[4*(i==m) + 2**N*random.randint(-2,2) for i in range(m+1)]
    g=[1 if i==0 else 2*(i==n) for i in range(n+1)]; g=[c+2**N*random.randint(-2,2) for c in g]
    if f[-1]>0 and g[-1]>0:
        B=sylv_solve(f,g); r=r_of(f,g)
        if not (v(B)==1 and v(r)==0): bad+=1;print("b fail",f,g,B,r)
    # family a
    N=n+1
    f=[2*(i==m)+2**N*random.randint(-2,2) for i in range(m+1)]
    g=[3 if i==0 else 2*(i==n) for i in range(n+1)]; g=[c+2**N*random.randint(-2,2) for c in g]
    if f[-1]>0 and g[-1]>0:
        B=sylv_solve(f,g)
        if B%2==0 or gcd(f[-1],g[-1])%2: bad+=1;print("a fail",f,g,B)
    # family c (n>=2)
    if n>=2:
        N=n+1
        f=[2,0]+[0]*(m-1); f[m]+=2; f=[c+2**N*random.randint(-2,2) for c in f]
        g=[2]+[0]*(n-1)+[1]; g=[c+2**N*random.randint(-2,2) for c in g]
        if f[-1]>0 and g[-1]>0:
            R=res(f,g); r=r_of(f,g)
            if not (v(R)==n and v(r)<=1 and gcd(f[-1],g[-1])%2==1): bad+=1;print("c fail",f,g,R,r)
print("family failures",bad)
