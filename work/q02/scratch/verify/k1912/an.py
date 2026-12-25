# own A_n tables: Murnaghan-Nakayama + Frobenius splitting, mod a prime where sqrt(-1), sqrt(odd l<=n) exist
import sys
from functools import lru_cache
from math import factorial,prod
from sympy import isprime, sqrt_mod, factorint
def parts(n,m=None):
    m=m or n
    if n==0: yield (); return
    for a in range(min(n,m),0,-1):
        for r in parts(n-a,a): yield (a,)+r
@lru_cache(None)
def mn(beta,mu):   # beta = sorted beta-set (frozen tuple), mu partition
    if not mu: return 1
    r=mu[0]; S=set(beta); t=0
    for b in beta:
        if b>=r and b-r not in S:
            h=sum(1 for x in beta if b-r<x<b)
            t+=(-1)**h*mn(tuple(sorted((S-{b})|{b-r})),mu[1:])
    return t
def run(n):
    P=list(parts(n))
    conj=lambda l: tuple(sum(1 for x in l if x>i) for i in range(l[0]))
    even=[m for m in P if (n-len(m))%2==0]
    split=lambda m: all(x%2 for x in m) and len(set(m))==len(m)
    def z(m):
        r=1
        for a in set(m): r*=a**m.count(a)*factorial(m.count(a))
        return r
    p=(1<<25)+1
    ls=[l for l in range(3,n+1,2) if isprime(l)]
    p+= (1-p)%8
    while not(isprime(p) and all(pow(l,(p-1)//2,p)==1 for l in ls)): p+=8
    rt={l:sqrt_mod(l,p) for l in ls}; im=sqrt_mod(-1,p)
    cols=[]
    for m in even:
        if split(m): cols+= [(m,1),(m,-1)]
        else: cols.append((m,0))
    K=len(cols); inv=[]
    for j,(m,s) in enumerate(cols):
        if s==0: inv.append(j)
        else:
            e=((n-len(m))//2)%2   # real iff (n-len)/2 even
            inv.append(j if e==0 else cols.index((m,-s)))
    rows=[]; half=(p+1)//2
    for l in P:
        c=conj(l)
        if l<c: continue
        L=len(l); beta=tuple(sorted(l[i]+L-1-i for i in range(L)))
        v={m:mn(beta,m) for m in even}
        if l!=c: rows.append([v[m]%p for m,s in cols])
        else:
            h=tuple(2*(l[i]-i)-1 for i in range(L) if l[i]-i>0)
            e=((n-len(h))//2)%2
            # sqrt(eps*prod h)
            q=im if e else 1
            for f,a in factorint(prod(h)).items():
                q=q*pow(f,a//2,p)*(rt[f] if a%2 else 1)%p
            for t in (1,-1):
                rows.append([((v[m]+(t*s*q if m==h else 0))*half)%p for m,s in cols])
    assert len(rows)==K
    # orthogonality check mod p
    G=factorial(n)//2
    w=[pow(z(m),-1,p) *2%p if s==0 else pow(z(m),-1,p) for m,s in cols] # 1/|C_An|: split z, nonsplit z/2
    for a in range(0,K,max(1,K//12)):
        for b in range(K):
            assert sum(rows[a][j]*rows[b][inv[j]]*w[j] for j in range(K))%p==(a==b)
    print("Alt%d"%n,K,p); print(*inv)
    for r in rows: print(*r)
    print([m for m,s in cols].index((1,)*n))
idc=0
for n in range(int(sys.argv[1]),int(sys.argv[2])+1): run(n)
