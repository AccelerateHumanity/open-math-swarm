"""Alternating LP / tie-breaking search for bad random-order greedy OSW instances.
usage: altlp.py m n seconds seed [opt sizes e.g. 1,1,1]
Given greedy decisions (function of state,item) the worst valuations solve an LP; given valuations
the worst tie-breaking solves a DP. Alternate, with random perturbation of decisions."""
import sys,time,random,pickle,itertools,os
import numpy as np, scipy.sparse as sp, highspy
from scipy.optimize import linprog
m,n,T,seed=map(int,sys.argv[1:5]); rnd=random.Random(seed)
sizes=list(map(int,sys.argv[5].split(','))) if len(sys.argv)>5 else None
N=1<<m
def var(i,S): return i*N+S
R=[];C=[];V=[];b=[];r=0
def add(coefs,rhs=0):
    global r
    for c,v in coefs: R.append(r);C.append(c);V.append(v)
    b.append(rhs); r+=1
for i in range(n):
    for a in range(m):
        add([(var(i,(N-1)^(1<<a)),1),(var(i,N-1),-1)])
        for c in range(a):
            for S in range(N):
                if not S>>a&1 and not S>>c&1:
                    add([(var(i,S|1<<a|1<<c),1),(var(i,S),1),(var(i,S|1<<a),-1),(var(i,S|1<<c),-1)])
base=(list(R),list(C),list(V),list(b),r)
def solve(dec,O):
    """dec: function(state,j)->agent. state tuple of masks"""
    rr,cc,vv,bb,k=base; rr=list(rr);cc=list(cc);vv=list(vv);bb=list(bb)
    layer={tuple([0]*n):1.0}; obj=np.zeros(n*N)
    for t in range(m):
        new={}
        for st,p in layer.items():
            used=0
            for x in st: used|=x
            free=[j for j in range(m) if not used>>j&1]
            for j in free:
                a=dec(st,j)
                for i in range(n):
                    if i!=a:
                        rr+= [k]*4; cc+=[var(i,st[i]|1<<j),var(i,st[i]),var(a,st[a]|1<<j),var(a,st[a])]; vv+=[1,-1,-1,1]; bb.append(0);k+=1
                s2=list(st); s2[a]|=1<<j; s2=tuple(s2)
                new[s2]=new.get(s2,0)+p/len(free)
        layer=new
    for st,p in layer.items():
        for i in range(n): obj[var(i,st[i])]+=p
    A=sp.csr_matrix((vv,(rr,cc)),shape=(k,n*N))
    Aeq=sp.lil_matrix((1,n*N))
    for i in range(n): Aeq[0,var(i,O[i])]+=1
    bounds=[(0,0) if S==0 else (0,None) for i in range(n) for S in range(N)]
    s=linprog(obj,A_ub=A,b_ub=bb,A_eq=sp.csr_matrix(Aeq),b_eq=[1],bounds=bounds,method='highs')
    if s.status!=0: return None
    return s.fun,s.x.reshape(n,N)
def worst(f,eps=1e-7,noise=0):
    memo={};D={}
    sys.setrecursionlimit(10000)
    full=N-1
    def go(st,used):
        if used==full: return sum(f[i][st[i]] for i in range(n))
        if st in memo: return memo[st]
        tot=0;c=0
        for j in range(m):
            if used>>j&1: continue
            g=[f[i][st[i]|1<<j]-f[i][st[i]] for i in range(n)]; M=max(g)
            best=None
            for i in range(n):
                if g[i]>=M-eps:
                    s2=list(st);s2[i]|=1<<j
                    v=go(tuple(s2),used|1<<j)+rnd.random()*noise
                    if best is None or v<best-1e-12: best=v;ba=i
            D[st,j]=ba; tot+=best;c+=1
        memo[st]=tot/c
        return tot/c
    v=go(tuple([0]*n),0)
    return v,D
best=9;t0=time.time();it=0
while time.time()-t0<T:
    # random opt partition, random start
    if sizes: lab=[i for i,s in enumerate(sizes) for _ in range(s)]
    else: lab=[rnd.randrange(n) for _ in range(m)]
    O=[sum(1<<j for j in range(m) if lab[j]==i) for i in range(n)]
    f=np.zeros((n,N))
    for i in range(n):   # random coverage
        for _ in range(6):
            w=rnd.random(); c=sum(1<<j for j in range(m) if rnd.random()<0.4)
            f[i]+=[w*(1 if S&c else 0) for S in range(N)]
    cur=9;stall=0;f0=f
    while stall<12 and time.time()-t0<T:
        it+=1
        nz=[0,1e-3,.02,.1,.3][min(4,stall//2)] if stall else 0
        g=f
        if stall%3==2:
            g=f+0; 
            q=np.random.default_rng(rnd.randrange(1<<30))
        v,De=worst(g,1e-7 if stall%3!=2 else rnd.choice([.01,.03,.06]),nz)
        res=solve(lambda st,j:De.get((st,j),0),O)
        if res is None: stall+=1;continue
        if res[0]<cur-1e-7: cur,f=res[0],res[1];stall=0
        else:
            stall+=1
            if res[0]<cur+1e-7: f=res[1]
    if cur<best-1e-7:
        best=cur;print(f"{time.time()-t0:.0f}s it{it} m{m} n{n} O{lab} ratio {best:.6f}",flush=True)
        pickle.dump((best,O,f),open(f"/root/lab/tmp/B_{m}_{n}_{seed}.pkl","wb"))
print("done",it,best)
