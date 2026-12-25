# Conj 5.3 of 2604.06615: N(E^theta_{lambda/mu}) Lorentzian for border strips; E=sum_{alpha |= n} K_{theta,gamma|alpha} p_alpha
import sys, itertools, numpy as np
from functools import lru_cache
def partitions(n,mx=None):
    if mx is None: mx=n
    if n==0: yield (); return
    for k in range(min(n,mx),0,-1):
        for p in partitions(n-k,k): yield (k,)+p
def comps(n):
    for mask in range(1<<(n-1)):
        c=[];cur=1
        for i in range(n-1):
            if mask>>i&1: c.append(cur);cur=1
            else: cur+=1
        c.append(cur); yield tuple(c)
@lru_cache(None)
def kostka(sh,w):
    # sh partition tuple, w tuple content (sorted descending allowed since symmetric)
    if not w: return 1 if sum(sh)==0 else 0
    k=w[-1]; rest=w[:-1]; tot=0
    # remove horizontal strip of size k from sh
    sh=list(sh); L=len(sh)
    def rec(i,left,cur):
        nonlocal tot
        if i==L:
            if left==0:
                nsh=tuple(x for x in cur if x>0); tot_add(nsh)
            return
        lo=sh[i+1] if i+1<L else 0
        for r in range(0,min(left,sh[i]-lo)+1):
            rec(i+1,left-r,cur+[sh[i]-r])
    res=[0]
    def tot_add(nsh): res[0]+=kostka(nsh,rest)
    rec(0,k,[])
    return res[0]
@lru_cache(None)
def p_to_m(alpha,mu):
    # coefficient of x^mu (mu vector) in prod p_{alpha_i}
    alpha=sorted(alpha,reverse=True)
    def rec(i,rem):
        if i==len(alpha): return 1 if all(r==0 for r in rem) else 0
        t=0;seen=set()
        for j in range(len(rem)):
            if rem[j]>=alpha[i] :
                r2=list(rem);r2[j]-=alpha[i];t+=rec(i+1,r2)
        return t
    return rec(0,list(mu))
def Epoly(theta,gamma):
    n=len(gamma); coef={}  # by p-type (sorted alpha) -> coefficient
    for a in comps(n):
        meld=[];pos=0
        for ai in a: meld.append(sum(gamma[pos:pos+ai]));pos+=ai
        K=kostka(theta,tuple(sorted(meld,reverse=True)))
        if K: key=tuple(sorted(a,reverse=True)); coef[key]=coef.get(key,0)+K
    return coef
def mono(coef,n):
    # monomial coefficients on partitions of n
    return {mu:sum(c*p_to_m(al,mu) for al,c in coef.items()) for mu in partitions(n)}
def check(coef,n,N):
    M=mono(coef,n)
    def c(vec):
        key=tuple(sorted([v for v in vec if v],reverse=True))
        return M.get(key,0) if len(key)<=N else 0
    # support M-convex check on vectors in N vars
    supp=[v for v in itertools.product(range(n+1),repeat=N) if sum(v)==n and c(v)>0] if N<=4 else None
    if supp is not None:
        S=set(supp)
        for a in supp:
            for b in supp:
                for i in range(N):
                    if a[i]>b[i] and not any(a[j]<b[j] and tuple(a[k]-(k==i)+(k==j) for k in range(N)) in S for j in range(N)):
                        return "notMconvex",a,b
    worst=-1
    for beta in partitions(n-2):
        if len(beta)>N: continue
        b=list(beta)+[0]*(N-len(beta))
        Q=np.array([[c([b[k]+(k==i)+(k==j) for k in range(N)]) for j in range(N)] for i in range(N)],float)
        ev=np.linalg.eigvalsh(Q)
        if (ev>1e-9*max(1,abs(ev).max())).sum()>1: return "hess",beta,ev
    return None
if __name__=="__main__":
    lo,hi,Nmax=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3])
    for d in range(lo,hi+1):
        bad=0;cnt=0
        for gamma in comps(d):
            n=len(gamma)
            if n<2: continue
            for theta in partitions(d):
                coef=Epoly(theta,gamma)
                if not coef: continue
                cnt+=1
                r=check(coef,n,n)
                if r: bad+=1; print("FAIL",d,gamma,theta,r[0],r[1],flush=True) if bad<10 else None
        print("d",d,"checked",cnt,"fails",bad,flush=True)
