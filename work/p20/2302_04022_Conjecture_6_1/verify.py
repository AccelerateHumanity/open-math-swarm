# Exact check, independent of the closed formulas: characters by the Murnaghan-Nakayama rule.
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial as f
from itertools import combinations
@lru_cache(None)
def chi(lam, mu):                      # beta-set form of Murnaghan-Nakayama
    if not mu: return 1
    if mu[0]==1:                       # hook length formula
        n=sum(lam); conj=[sum(1 for x in lam if x>j) for j in range(lam[0])] if lam else []
        h=1
        for i,x in enumerate(lam):
            for j in range(x): h*=x-j+conj[j]-i-1
        return f(n)//h
    k=mu[0]; m=len(lam); b=[lam[i]+m-1-i for i in range(m)]; t=0
    for x in b:
        y=x-k
        if y>=0 and y not in b:
            s=sum(1 for z in b if y<z<x)
            c=sorted([z for z in b if z!=x]+[y],reverse=True)
            t+=(-1)**s*chi(tuple(v for v in (c[i]-(m-1-i) for i in range(m)) if v),mu[1:])
    return t
def parts(n): return {'1^n':(1,)*n,'(n-2,1^2)':(n-2,1,1),'(3,1^{n-3})':(3,)+(1,)*(n-3),'(2^2,1^{n-4})':(2,2)+(1,)*(n-4)}
def lam(p,n,I): return sum(F(comb(n,k)*f(k-1)*chi(p,(k,)+(1,)*(n-k)),chi(p,(1,)*n)) for k in I)
print({k:str(lam(p,23,(19,22,23))) for k,p in parts(23).items()})
def T(n,I): return sum(F(2*n-k-3,f(n-k)) for k in I if k<n-1)
for n in (7,9,11,13):                  # every I: strict inequality, and the difference identities
    ps=parts(n); tab={k:{q:lam(p,n,(k,)) for q,p in ps.items()} for k in range(2,n+1)}; cnt=0
    for r in range(n-2):
        for O in combinations(range(2,n-1),r):
            I=O+(n-1,n); a,b,c,d=[sum(tab[k][q] for k in I) for q in ps]
            assert b>=c and (b==c)==all(k%2 for k in O)
            if b==c:
                assert a-c==n*f(n-3)*(T(n,I)-1) and d-c==2*f(n-4)*(1-T(n,I))
            assert (c<max(a,b,d))==(not(b==c and T(n,I)==1)); assert c<max(a,b,d); cnt+=1
    print(n,cnt,'sets I, conjecture holds')
# all solutions of  sum_{k in O}(2n-k-3)/(n-k)! = 1, O odd lengths, i.e. j=n-k even, 4<=j<=n-3
for n in range(7,400,2):
    w=[(j,F(n+j-3,f(j))) for j in range(4,n-2,2) ]
    def rec(i,s,ch):
        if s==1: yield tuple(ch); return
        if s>1 or i==len(w) or s+sum(x for _,x in w[i:])<1: return
        yield from rec(i+1,s+w[i][1],ch+[w[i][0]]); yield from rec(i+1,s,ch)
    for sol in rec(0,F(0),[]): print('counterexample n=',n,'I=',[n-j for j in sol]+[n-1,n])
n=717; print(T(n,(711,716,717)))
