# E[FS] for Boolean / coGrassmannian / 321-avoiding permutations (arXiv 2604.02964 Conj 7.7)
import itertools
from fractions import Fraction as Fr
from collections import Counter,defaultdict
def chi(w):
    m=0;r=[]
    for x in w:
        r.append(0 if x>m else 1); m=max(m,x)
    return tuple(r)
def av(w,p):
    k=len(p)
    return not any(all((w[c[a]]<w[c[b]])==(p[a]<p[b]) for a in range(k) for b in range(a+1,k)) for c in itertools.combinations(range(len(w)),k))
def booldist(n):
    # automaton: state a_j; chi_j from (a_{j-1},a_j)
    d={(0,()):1}
    for j in range(1,n+1):
        e=Counter()
        for (a,c),m in d.items():
            for b in ((0,1) if j<n else (0,)):
                if a==0: e[(b,c+(0,))]+=m
                else:
                    e[(b,c+(1,))]+=m
                    if b==1: e[(b,c+(0,))]+=m
        d=e
    r=Counter()
    for (a,c),m in d.items(): r[c]+=m
    return r
def cogr(n):
    s=set()
    for k in range(n+1):
        for S in itertools.combinations(range(n),k):
            w=[0]*n;x=1
            for i in S: w[i]=x;x+=1
            for i in range(n):
                if i not in S: w[i]=x;x+=1
            s.add(tuple(w))
    return s
def EFS(D):
    T=sum(D.values());n=len(next(iter(D)));t=0
    for u,mu in D.items():
        for v,mv in D.items():
            s=best=n
            for j in range(n-1,-1,-1):
                s+=u[j]+v[j]-1; best=max(best,s)
            t+=best*mu*mv
    return Fr(t,T*T)
