# Independent referee check. Exact integers; sqrt rounded UP on a 10^-30 grid.
from math import isqrt, factorial as f, exp, sqrt
from fractions import Fraction as Q
from functools import lru_cache
import sys
N=61; SC=10**30
def csq(v): return isqrt(v*SC*SC)+1            # >= SC*sqrt(v)
t=[1,1]
for n in range(2,N+1): t.append(t[-1]+(n-1)*t[-2])
def roots(j,m):                                 # square roots of m j-cycles
    if j%2==0:
        return 0 if m%2 else f(m)//(f(m//2)*2**(m//2))*j**(m//2)
    return sum(f(m)//(f(m-2*k)*f(k)*2**k)*j**k for k in range(m//2+1))
s=[1]+[0]*N; Z=[SC]+[0]*N; c=[1]+[0]*N
E=[[SC,0]]+[[0,0] for _ in range(N)]            # sum sqrt z by parity
S=[SC]+[0]*N                                    # distinct odd parts, sum sqrt z
up=lambda a,b:-(-a*b//SC)
for j in range(1,N+1):
    s2=[0]*(N+1);Z2=[0]*(N+1);E2=[[0,0] for _ in range(N+1)]
    for m in range(N//j+1):
        r=roots(j,m); q=csq(j**m*f(m)) if m else SC; p=(j-1)*m%2
        for i in range(N+1-j*m):
            s2[i+j*m]+=s[i]*r; Z2[i+j*m]+=up(Z[i],q)
            for a in(0,1): E2[i+j*m][a^p]+=up(E[i][a],q)
    s,Z,E=s2,Z2,E2
    if j%2:
        for i in range(N,j-1,-1):
            c[i]+=c[i-j]; S[i]+=up(S[i-j],csq(j))
worst=(0,0)
for n in range(5,60):
    W=E[n][0]+S[n]-isqrt(f(n)*SC*SC)            # upper bound
    L=(s[n]-t[n]+c[n])*SC+up(csq(c[n]),W)
    assert L<=t[n]*SC; worst=max(worst,(L/(t[n]*SC),n))
print("(*) with F dropped, 5..59, worst",worst)
for n in (3,4): print(n,"lhs",s[n]-t[n]+c[n]+sqrt(c[n])*(E[n][0]+S[n]-isqrt(f(n)*SC*SC))/SC)
print("D n<=17 max", max((s[n]-t[n])/t[n-1] for n in range(1,18)), "all<=61", all(s[n]-t[n]<=t[n-1] for n in range(1,62)))
print("Z/sqrt(n!) n<=10 max", max((Z[n]/SC/sqrt(f(n)),n) for n in range(11)))
print("Z'/sqrt n! at 60",Z[60]/SC/sqrt(f(60))-1)
print("kappa",[t[n]/sqrt(f(n))/exp(.8*sqrt(n)) for n in (60,61)])
# direct character tables via beta-set Murnaghan-Nakayama
sys.setrecursionlimit(10000)
def parts(n,m=None):
    m=n if m is None else m
    if n==0: yield (); return
    for k in range(min(n,m),0,-1):
        for r in parts(n-k,k): yield (k,)+r
@lru_cache(None)
def chi(l,mu):
    if not mu: return 1
    k=mu[0]; b=[x+len(l)-1-i for i,x in enumerate(l)]; B=set(b); tot=0
    for x in b:
        y=x-k
        if y>=0 and y not in B:
            sg=sum(y<w<x for w in b); nb=sorted((B-{x})|{y},reverse=True)
            nl=tuple(v for v in(w-(len(nb)-1-i) for i,w in enumerate(nb)) if v)
            tot+=(-1)**sg*chi(nl,mu[1:])
    return tot
conj=lambda l:tuple(sum(x>i for x in l) for i in range(l[0]))
for n in range(2,16):
    P=list(parts(n)); tot=Q(0); full=0
    for mu in P:
        G=sum(chi(l,mu) for l in P); full+=G
        if (n-len(mu))%2: assert G==0; continue
        T=sum(chi(l,mu) for l in P if conj(l)==l)
        e=2 if len(set(mu))==len(mu) and all(x%2 for x in mu) else 1
        z=1
        for j in set(mu): z*=j**mu.count(j)*f(mu.count(j))
        assert T*T<=c[n]*z
        tot+=Q(e*(G+T),2)
        if len(mu)==n: g=Q(G+T,2); assert G==t[n]
    assert full==s[n] and tot<=2*g
    print(n,"s",tot,"Gamma_e",g,float(tot/g))
