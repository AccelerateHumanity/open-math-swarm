"""Checks for Property S for A_n.  Exact part: Murnaghan-Nakayama, integers only.
Bound part: floating point evaluation of the Cauchy-Schwarz inequality (*)."""
import sys
from math import factorial, sqrt, exp, lgamma, comb
from functools import lru_cache
from collections import Counter
N_EXACT=int(sys.argv[1]) if len(sys.argv)>1 else 18
t=[1,1]
for n in range(2,400): t.append(t[-1]+(n-1)*t[-2])
def parts(n,m=None):
    if m is None: m=n
    if n==0: yield (); return
    for k in range(min(n,m),0,-1):
        for r in parts(n-k,k): yield (k,)+r
@lru_cache(None)
def chi(beta,mu):           # beta: decreasing beta-set of lambda, mu: cycle type (decreasing)
    if not mu: return 1
    r=mu[0]; s=set(beta); tot=0
    for b in beta:
        if b>=r and b-r not in s:
            sg=sum(1 for x in beta if b-r<x<b)
            nb=tuple(sorted((s-{b})|{b-r},reverse=True))
            tot+=(-1)**sg*chi(nb,mu[1:])
    return tot
def beta(l): k=len(l); return tuple(l[i]+k-1-i for i in range(k))
def conj(l): return tuple(sum(1 for x in l if x>i) for i in range(l[0])) if l else ()
def odd_df(m):              # (m-1)!! for even m
    v=1
    for k in range(1,m,2): v*=k
    return v
def roots(mu):              # number of square roots of a permutation of type mu
    v=1
    for j,m in Counter(mu).items():
        if j%2==0:
            if m%2: return 0
            v*=odd_df(m)*j**(m//2)
        else: v*=sum(comb(m,2*k)*odd_df(2*k)*j**k for k in range(m//2+1))
    return v
def z(mu):
    v=1
    for j,m in Counter(mu).items(): v*=j**m*factorial(m)
    return v
def exact(n):
    P=list(parts(n)); SC=[beta(l) for l in P if conj(l)==l]
    S2=0; sn=0; G2=0
    for mu in P:
        rt=roots(mu); sn+=rt
        if (n-len(mu))%2: continue
        split=all(x%2 for x in mu) and len(set(mu))==len(mu)
        T=sum(chi(b,mu) for b in SC)
        S2+=(2 if split else 1)*(rt+T)
        if len(mu)==n: G2=rt+T
    assert S2%2==0 and G2%2==0 if n>1 else True
    return S2,G2,sn,len(SC)
print("exact: n, s(A_n), Gamma_e(A_n), ratio, s(S_n)")
for n in range(2,N_EXACT+1):
    chi.cache_clear()
    S,G,sn,c=exact(n)
    print(n,S//2,G//2,round(S/G,5),sn, "Property S:",S<=2*G, " s_n<=i_n+i_{n-1}:",sn<=t[n]+t[n-1])
# power-series data for the bounds
M=80
def mulser(f,g): return [sum(f[i]*g[n-i] for i in range(n+1)) for n in range(M+1)]
s=[1]+[0]*M; Z=[1.0]+[0.0]*M; c=[1]+[0]*M; q=[1]+[0]*M
Zodd=[1.0]+[0.0]*M  # signed, to isolate even classes
for j in range(1,M+1):
    f=[0]*(M+1); g=[0.0]*(M+1); h=[0.0]*(M+1)
    for m in range(M//j+1):
        f[j*m]=roots((j,)*m); g[j*m]=sqrt(j**m*factorial(m)); h[j*m]=(-1)**((j-1)*m)*g[j*m]
    s=mulser(s,f); Z=mulser(Z,g); Zodd=mulser(Zodd,h)
    if j%2: c=[c[n]+(c[n-j] if n>=j else 0) for n in range(M+1)]
print("bound: n, Z_n/sqrt(n!), max; crude (E<=2 sqrt(c)Z'), sharper (even classes, m_mu)")
# D = sum over split classes of sqrt(z)
D=[1.0]+[0.0]*M
for j in range(1,M+1,2): D=[D[n]+(sqrt(j)*D[n-j] if n>=j else 0) for n in range(M+1)]
for n in range(2,M+1):
    r=sqrt(factorial(n)); s1=s[n]-t[n]
    Zp=Z[n]-r; Ze=(Z[n]+Zodd[n])/2-r+D[n]
    crude=(s1+c[n]+2*sqrt(c[n])*Zp)/t[n]; sharp=(s1+c[n]+sqrt(c[n])*Ze)/t[n]
    print(n,"c",c[n],"Z/r",round(Z[n]/r,4),"Z'/r",round(Zp/r,4),"s'/i_(n-1)",round(s1/t[n-1],4),"crude",round(crude,4),"sharp",round(sharp,4),"kappa",round(t[n]/r/exp(.8*sqrt(n)),4),"c/exp",round(sqrt(c[n])/exp(.6413*sqrt(n)),4))
