# lower bounds b_m <= c(W_m, .) from the paper's lemmas only; compare with f=|chi(D)|
from kron import *
from t1h import hstrips
from collections import defaultdict
def conj(l): return tuple(sum(1 for x in l if x>i) for i in range(l[0])) if l else ()
def kostka(lam,mu,memo={}):
    if not mu: return 1 if not lam else 0
    k=(lam,mu)
    if k not in memo: memo[k]=sum(kostka(e,mu[:-1]) for e in hstrips(lam,mu[-1]))
    return memo[k]
# sum_{l(nu)<=4,|nu|=L} s_nu: use l<=4 generating via Jacobi-Trudi is messy; here LR by lattice filling
def skew4(lam,mu,cap=4):
    """number of LR fillings of lam/mu with entries <=cap (all contents)"""
    rows=[(mu[i] if i<len(mu) else 0,lam[i]) for i in range(len(lam))]
    cells=[(i,j) for i,(a,b) in enumerate(rows) for j in range(b-1,a-1,-1)]
    T={}; cnt=[0]*(cap+1)
    def rec(k):
        if k==len(cells): return 1
        i,j=cells[k]; lo=T.get((i-1,j),0)+1; hi=T.get((i,j+1),cap); s=0
        for v in range(lo,hi+1):
            if v==1 or cnt[v-1]>cnt[v]:
                cnt[v]+=1;T[(i,j)]=v; s+=rec(k+1); cnt[v]-=1; del T[(i,j)]
        return s
    return rec(0)
b={1:{(1,):1},2:{(3,):1,(2,1):1,(1,1,1):1}}
for m in range(3,int(sys.argv[1])+1):
    N=m*(m+1)//2; g,f=G(m); rho=tuple(range(m,0,-1)); cur={}
    for l in P(N)[0]:
        v=kostka(conj(l),rho)
        v=max(v,sum(b[m-1][e] for e in hstrips(l,m)))
        cur[l]=v
    if m<=5:
        for l in cur:
            t=0
            for mu in P(N-2*m+1)[0]:
                if len(mu)<=len(l) and all(x<=y for x,y in zip(mu,l)): t+=b[m-2][mu]*skew4(l,mu)
            cur[l]=max(cur[l],t)
    b[m]=cur; assert all(cur[l]<=g[l] for l in cur)
    bad=[(l,cur[l],cur[conj(l)],f[l],g[l]) for l in cur if max(cur[l],cur[conj(l)])<=f[l]]
    bad1=[(l,cur[l],f[l],g[l]) for l in cur if cur[l]<=f[l] and f[l]>0]
    print(m,'both-side fail',len(bad),bad[:12],'| one-side fail',len(bad1),bad1[:5],flush=True)
