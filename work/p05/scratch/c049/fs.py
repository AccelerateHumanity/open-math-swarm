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
for n in range(2,8):
    B=Counter(chi(w) for w in itertools.permutations(range(1,n+1)) if av(w,(3,2,1)) and av(w,(3,4,1,2)))
    assert B==booldist(n),n
    A=Counter(chi(w) for w in itertools.permutations(range(1,n+1)) if av(w,(3,2,1)))
    G=Counter(chi(w) for w in cogr(n))
    print(n,"bool-n",float(EFS(B)-n),"cogr",float(EFS(G)-n),"321",float(EFS(A)-n))
import numpy as np
def boolE(n,dtype=float):
    # from right; state (au,av) = a_{j}; walk s, best m -> track d=best-s>=0 and E of best
    # joint weight table W[au][av][d], and M = sum weight*best
    K=n+2
    W=np.zeros((2,2,K));M=np.zeros((2,2,K));W[0,0,0]=1
    # trans: given b=a_j choose a=a_{j-1}, chi, weight (a_0=0 forced)
    T={0:[(0,0),(1,1)],1:[(0,0),(1,1),(1,0)]}
    for j in range(n,0,-1):
        W2=np.zeros_like(W);M2=np.zeros_like(M)
        for bu in(0,1):
            for bv in(0,1):
                for au,cu in T[bu]:
                    for av_,cv in T[bv]:
                        if j==1 and (au or av_): continue
                        st=cu+cv-1
                        w=W[bu,bv];m=M[bu,bv]
                        if st==0: W2[au,av_]+=w;M2[au,av_]+=m
                        elif st==-1: W2[au,av_,1:]+=w[:-1];M2[au,av_,1:]+=m[:-1]
                        else:
                            W2[au,av_,:-1]+=w[1:];M2[au,av_,:-1]+=m[1:]
                            W2[au,av_,0]+=w[0];M2[au,av_,0]+=m[0]+w[0]
        s=W2.sum();W=W2/s;M=M2/s
    return M.sum()/W.sum()
print([boolE(n) for n in(2,3,5,7)])
for n in(100,500,1000,2000,3000,4000): print("bool",n,boolE(n))
