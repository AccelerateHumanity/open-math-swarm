"""Alternating LP / tie-breaking search for bad random-order greedy OSW instances.
usage: lp_search.py m decoys seconds seed [optparts e.g. 0,1,2,3]
Fixed greedy policy (history -> agent) => LP over valuations; then re-optimise ties by DP."""
import sys,time,random,pickle,os
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog
m=int(sys.argv[1]); dec=int(sys.argv[2]); T=float(sys.argv[3]); seed=int(sys.argv[4])
part=[int(x) for x in sys.argv[5].split(',')] if len(sys.argv)>5 else list(range(m))
rng=random.Random(seed); nrng=np.random.default_rng(seed)
no=max(part)+1; n=no+dec; N=1<<m
O=[0]*n
for j,a in enumerate(part): O[a]|=1<<j
idx=lambda a,S:a*N+S
R=[];C=[];V=[];nr=0
def add(L,ts):
    r=L[3]; 
    for c,v in ts: L[0].append(r);L[1].append(c);L[2].append(v)
    L[3]+=1
base=[[],[],[],0]
full=N-1
for a in range(n):
    for j in range(m): add(base,[(idx(a,full^(1<<j)),1),(idx(a,full),-1)])
    for i in range(m):
        for j in range(i):
            for S in range(N):
                if not S>>i&1 and not S>>j&1:
                    b=S|1<<i; c=S|1<<j
                    add(base,[(idx(a,b|c),1),(idx(a,S),1),(idx(a,b),-1),(idx(a,c),-1)])
from math import factorial
bounds=[(0,0) if k%N==0 else (0,None) for k in range(n*N)]
Aeq=sp.csr_matrix(([1.0]*n,([0]*n,[idx(a,O[a]) for a in range(n)])),shape=(1,n*N))
def dp(f,pref=None,noise=0.0,tol=1e-7,follow=None):
    """choose min-total greedy continuation; returns value, policy as dict state->agent"""
    memo={}
    def rec(st,arr):
        # st: tuple of bundles
        if arr==full: return 0.0
        k=(st,arr)
        if k in memo: return memo[k][0]
        tot=0;ch={}
        rem=[j for j in range(m) if not arr>>j&1]
        for j in rem:
            g=[f[a][st[a]|1<<j]-f[a][st[a]] for a in range(n)]
            M=max(g)
            best=None
            for a in range(n):
                if g[a]>=M-tol:
                    s=list(st);s[a]|=1<<j
                    v=rec(tuple(s),arr|1<<j)+M+rng.random()*(1e-9+noise)
                    if best is None or v<best[0]: best=(v,a)
            tot+=best[0];ch[j]=best[1]
        memo[k]=(tot/len(rem),ch)
        return memo[k][0]
    v=rec((0,)*n,0)
    return v,memo
def lp(memo):
    L=[[],[],[],0]; c=np.zeros(n*N)
    st0=((0,)*n,0); w={st0:1.0}; q=[st0]
    k=0
    while k<len(q):
        s=q[k];k+=1; st,arr=s
        if arr==full:
            for a in range(n): c[idx(a,st[a])]+=w[s]
            continue
        ch=memo[s][1]; 
        for j,a in ch.items():
            t=list(st);t[a]|=1<<j;t=(tuple(t),arr|1<<j)
            if t not in w: w[t]=0;q.append(t)
            w[t]+=w[s]/len(ch)
            for b in range(n):
                if b!=a: add(L,[(idx(b,st[b]|1<<j),1),(idx(b,st[b]),-1),(idx(a,st[a]|1<<j),-1),(idx(a,st[a]),1)])
    c[0]=0
    A=sp.csr_matrix((base[2]+L[2],(base[0]+[x+base[3] for x in L[0]],base[1]+L[1])),shape=(base[3]+L[3],n*N))
    A.sum_duplicates()
    r=linprog(c,A_ub=A,b_ub=np.zeros(A.shape[0]),A_eq=Aeq,b_eq=[1.0],bounds=bounds,method='highs')
    if r.x is None: return None
    return r.fun,r.x.reshape(n,N)
def randf():
    # random coverage-ish valuations
    U=6; f=np.zeros((n,N))
    for a in range(n):
        w=nrng.random(U); cov=nrng.random((m,U))<0.4
        for S in range(1,N):
            f[a,S]=w[np.any(cov[[j for j in range(m) if S>>j&1]],axis=0)].sum()
    return f
def mutate(f,eps):
    return f+0  # valuations kept; randomness enters via tolerance
t0=time.time();G=9;out=os.path.dirname(os.path.abspath(__file__))
best=9;cnt=0
while time.time()-t0<T:
    f=randf(); v,mem=dp(f)
    cur=9;stall=0;cf=None
    while time.time()-t0<T and stall<12:
        r=lp(mem);cnt+=1
        if r is None: break
        if r[0]<cur-1e-7: cur=r[0];cf=r[1];stall=0
        else: stall+=1
        # kick: enlarge tolerance (near-ties) when stalled
        tol=1e-7 if stall<3 else rng.choice([1e-7,.01,.03,.08])/m
        base_f=r[1] if stall<6 or rng.random()<.5 else cf
        v,mem=dp(base_f,tol=tol,noise=0.0 if stall<2 else rng.choice([0,.01,.05]))
    if cur<G-1e-7:
        G=cur; print(f"m{m} dec{dec} part{part} t={time.time()-t0:.0f} lps={cnt} best={G:.6f}",flush=True)
        pickle.dump((G,m,n,O,cf),open(f"/root/lab/tmp/oswC_{m}_{dec}_{sum(p*10**i for i,p in enumerate(part))}_{seed}.pkl","wb"))
print("end",G,cnt)
