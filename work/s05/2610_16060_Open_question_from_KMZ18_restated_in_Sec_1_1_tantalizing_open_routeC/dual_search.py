"""Dual-guided local search on the greedy policy (variant of lp_search.py). Alternating LP / tie-breaking search for bad random-order greedy OSW instances.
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
def dp(f,force={},noise=0.0,tol=1e-7,dirs=None):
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
            fo=force.get((st,arr,j))
            best=None
            for a in range(n):
                if (g[a]>=M-tol if fo is None else a==fo):
                    s=list(st);s[a]|=1<<j
                    v=rec(tuple(s),arr|1<<j)+M+rng.random()*(1e-9+noise)
                    if best is None or v<best[0]: best=(v,a)
            tot+=best[0];ch[j]=best[1]
        memo[k]=(tot/len(rem),ch)
        return memo[k][0]
    v=rec((0,)*n,0)
    return v,memo
def lp(memo):
    L=[[],[],[],0]; c=np.zeros(n*N); seen={}; info=[]
    st0=((0,)*n,0); w={st0:1.0}; q=[st0]
    k=0
    while k<len(q):
        s=q[k];k+=1; st,arr=s
        if arr==full:
            for a in range(n): c[idx(a,st[a])]+=w[s]
            continue
        ch=memo[s][1]; wt=w[s]
        for j,a in ch.items():
            t=list(st);t[a]|=1<<j;t=(tuple(t),arr|1<<j)
            if t not in w: w[t]=0;q.append(t)
            w[t]+=w[s]/len(ch)
            for b in range(n):
                if b!=a:
                    key=(b,st[b],a,st[a],j)
                    if key in seen: info[seen[key]].append((st,arr,j,b)); continue
                    seen[key]=len(info); info.append([(st,arr,j,b)])
                    add(L,[(idx(b,st[b]|1<<j),1),(idx(b,st[b]),-1),(idx(a,st[a]|1<<j),-1),(idx(a,st[a]),1)])
    c[0]=0
    A=sp.csr_matrix((base[2]+L[2],(base[0]+[x+base[3] for x in L[0]],base[1]+L[1])),shape=(base[3]+L[3],n*N))
    A.sum_duplicates()
    r=linprog(c,A_ub=A,b_ub=np.zeros(A.shape[0]),A_eq=Aeq,b_eq=[1.0],bounds=bounds,method='highs')
    if r.x is None: return None
    lam=-r.ineqlin.marginals[base[3]:]
    return r.fun,np.maximum(r.x,0).reshape(n,N),[(lam[k],info[k]) for k in range(len(info)) if lam[k]>1e-9]

def randf():
    U=6; f=np.zeros((n,N))
    for a in range(n):
        w=nrng.random(U); cov=nrng.random((m,U))<0.4
        for S in range(1,N):
            f[a,S]=w[np.any(cov[[j for j in range(m) if S>>j&1]],axis=0)].sum()
    return f
def embed(fn):
    G0,m0,n0,O0,f0=pickle.load(open(fn,'rb')); f=np.zeros((n,N)); N0=1<<m0
    s=1.0
    for a in range(n0):
        for S in range(N): f[a,S]=f0[a][S&(N0-1)]
    for a in range(n0,n):
        for S in range(N): f[a,S]=rng.random()*0.3 if S>>(m-1)&1 and S.bit_count()==1 else 0
        for S in range(N): 
            if S>>(m-1)&1: f[a,S]=0.2
    # new item also valued by old agents like a random old item
    q=rng.randrange(m0)
    for a in range(n0):
        for S in range(N):
            if S>>(m-1)&1: f[a,S]=f0[a][(S&(N0-1))|1<<q]
    return f
t0=time.time();G=9;cnt=0
init=sys.argv[6] if len(sys.argv)>6 else None
tag=f"/root/lab/tmp/oswD_{m}_{dec}_{''.join(map(str,part))}_{seed}.pkl"
while time.time()-t0<T:
    f=embed(init) if init else randf(); f=f/sum(f[a][O[a]] for a in range(n)); v,mem=dp(f)
    r=lp(mem);cnt+=1
    if r is None: continue
    cur=r; stall=0; bestrun=r[0]; temp=.004
    while time.time()-t0<T and stall<150:
        fo={}
        if cur[2] and rng.random()<.85:
            L=cur[2]
            for (la,inf) in rng.choices(L,weights=[x[0] for x in L],k=rng.choice([1,1,1,2,3])):
                for (st,arr,j,b) in (inf if rng.random()<.7 else [rng.choice(inf)]): fo[(st,arr,j)]=b
            v,mem=dp(cur[1],force=fo)
        else: v,mem=dp(cur[1],tol=rng.choice([1e-7,1e-7,.01,.03])/m*4,noise=rng.choice([0,0,.003,.01,.03]))
        r=lp(mem);cnt+=1
        if r is None: stall+=1; continue
        te=temp*(1-stall/150)*rng.random()
        if r[0]<=cur[0]+te: cur=r
        if r[0]<bestrun-1e-7: bestrun=r[0];stall=0
        else: stall+=1
        if r[0]<G-1e-7:
            G=r[0]; print(f"m{m} dec{dec} part{part} t={time.time()-t0:.0f} lps={cnt} best={G:.6f}",flush=True)
            pickle.dump((G,m,n,O,r[1]),open(tag,"wb"))
    print("  run",round(bestrun,6),cnt,flush=True)
print("end",G,cnt)
