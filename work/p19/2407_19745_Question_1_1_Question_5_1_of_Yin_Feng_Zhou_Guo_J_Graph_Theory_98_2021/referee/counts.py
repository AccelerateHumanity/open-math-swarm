"""Referee's own computation of E_a (4-state transfer matrix) and checks.
State of a position of Delta: 0 = in F, 1 = moved, 2 = moved & marked f(j)=j, 3 = moved & marked f(j)=y_j.
3 cannot be followed (at y_j) by 0 or 2."""
from collections import Counter
from functools import lru_cache
from math import comb, factorial, perm
from itertools import permutations, combinations
import sys
W=[(1,0,0),(0,0,0),(0,0,1),(0,1,0)]
@lru_cache(None)
def comp(kind,L):
    out=Counter()
    for s0 in range(4):
        cur={(s0,)+W[s0]:1}
        for _ in range(L-1):
            nx=Counter()
            for (s,f,y,i),c in cur.items():
                for t in range(4):
                    if s==3 and t in(0,2): continue
                    w=W[t]; nx[(t,f+w[0],y+w[1],i+w[2])]+=c
            cur=nx
        for (s,f,y,i),c in cur.items():
            if kind=='c' and s==3 and s0 in(0,2): continue
            out[(f,y,i)]+=c
    return out
@lru_cache(None)
def poly(cy,pa):
    P=Counter({(0,0,0):1})
    for q in [comp('c',L) for L in cy]+[comp('p',L) for L in pa]:
        N=Counter()
        for (a,b,c),x in P.items():
            for (d,e,f),z in q.items(): N[(a+d,b+e,c+f)]+=x*z
        P=N
    return P
@lru_cache(None)
def rest(r,m,t,fr): # t marked, fr points outside Delta which must not be fixed
    return sum((-1)**q*comb(fr,q)*(factorial(r+m-t-q)//factorial(m)) for q in range(fr+1))
@lru_cache(None)
def Es(cy,pa,r,m):
    d=sum(cy)+sum(pa); res=Counter()
    for (a,y,i),c in poly(cy,pa).items():
        fr=r-d+a
        if fr<0 or y<a: continue
        res[a]+=c*(-1)**(i+y-a)*comb(y,a)*rest(r,m,y+i,fr)
    assert all(v==0 for a,v in res.items() if 2*a>d)
    return {a:v for a,v in res.items() if 2*a<=d}
def M(cy,pa,n,k,r):
    d=sum(cy)+sum(pa)
    return sum(comb(k-d,r-d+a)*v for a,v in Es(cy,pa,r,n-k).items())
def parts(n,mn):
    if n==0: yield ()
    for x in range(mn,n+1):
        for q in parts(n-x,x): yield (x,)+q
def types(d,mp):
    for c in range(d+1):
        for cy in parts(c,2):
            for pa in parts(d-c,1):
                if len(pa)<=mp: yield cy,pa
def typ(y,k):
    inv={v:i for i,v in enumerate(y)}; seen=set(); cy=[];pa=[]
    for i in range(k):
        if i not in inv and y[i]!=i:   # path start
            L=0;j=i
            while j<k: seen.add(j);L+=1;j=y[j]
            pa.append(L)
    for i in range(k):
        if i not in seen:
            L=0;j=i
            while j not in seen: seen.add(j);L+=1;j=y[j]
            if L>1: cy.append(L)
    return tuple(sorted(cy)),tuple(sorted(pa))
if __name__=='__main__':
    bad=0;cnt=0
    for n in range(3,8):
        for k in range(2,n+1):
            V=list(permutations(range(n),k)); rep={}
            for v in V: rep.setdefault(typ(v,k),v)
            for (cy,pa),y in rep.items():
                if not cy and not pa: continue
                C=Counter()
                for z in V:
                    a=sum(z[i]!=i for i in range(k)); b=sum(p!=q for p,q in zip(z,y))
                    if a==b: C[a]+=1
                for r in range(2,k+1):
                    cnt+=1
                    if C[r]!=M(cy,pa,n,k,r): bad+=1; print('BRUTE MISMATCH',n,k,r,cy,pa,C[r],M(cy,pa,n,k,r))
    print('brute comparisons',cnt,'bad',bad,flush=True)
    # part 1 conclusion
    for n in range(4,15):
        for k in range(2,n):
            for r in range(2,k+1):
                t=M((),(1,),n,k,r)
                for d in range(2,min(k,2*r)+1):
                    for cy,pa in types(d,n-k):
                        if M(cy,pa,n,k,r)>=t: print('  sec2 not strict' if n<6 else 'SEC2 FAIL',n,k,r,cy,pa)
    # termwise
    for m in range(1,8):
        for r in range(2,9):
            S=Es((),(1,),r,m)[0]
            for d in range(2,2*r+1):
                for cy,pa in types(d,m):
                    for a,e in Es(cy,pa,r,m).items():
                        if e>=comb(d-1,a)*S and not(a==0 and e==S): print('  nonstrict term r,m,d,a',r,m,d,a,cy,pa,e,comb(d-1,a)*S)
    print('part1 done',flush=True)
    def newton(g,N0,deg):
        v=[g(N0+i) for i in range(deg+1)];c=[]
        while v: c.append(v[0]); v=[q-p for p,q in zip(v,v[1:])]
        return c
    for r in range(6,15):
        Z=Es((2,),(),r,0)[0]; nt=0; F=set()
        for d in range(3,2*r+1):
            for cy in parts(d,2):
                nt+=1
                for a,e in Es(cy,(),r,0).items():
                    if e>=comb(d-2,a)*Z: F.add((cy,a))
        print('k=n r',r,'types',nt,'fails',F,[newton(lambda n:M((2,),(),n,n,r)-M(f[0],(),n,n,r),r,r+2) for f in F],flush=True)
    for r in (4,5):
        ok=True
        for d in range(2,2*r+1):
            for cy in parts(d,2):
                if cy==(3,): continue
                c=newton(lambda n:M((3,),(),n,n,r)-M(cy,(),n,n,r),max(8,d),r+3)
                if c[0]<=0 or min(c)<0: ok=False; print('FAIL',r,cy,c)
        print('r',r,'3-cycles unique max n>=8:',ok)
    for n,r in ((5,4),(6,4),(6,5),(7,4),(7,5)):
        print(n,r,sorted(((M(cy,(),n,n,r),cy) for d in range(2,n+1) for cy in parts(d,2)),reverse=True))
