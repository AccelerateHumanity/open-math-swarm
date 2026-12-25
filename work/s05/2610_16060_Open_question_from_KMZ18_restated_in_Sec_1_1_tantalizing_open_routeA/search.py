"""Alternating LP / worst-tie-break DP search for bad instances of random-order greedy OSW.
usage: search.py n m seconds seed [opt pattern as string of agent digits]"""
import sys,time,random,math
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
n,m=int(sys.argv[1]),int(sys.argv[2]);T=float(sys.argv[3]);seed=int(sys.argv[4])
rng=random.Random(seed);N=1<<m;TOL=1e-7
pat=[int(c) for c in sys.argv[5]] if len(sys.argv)>5 else None
rows=[];cols=[];vals=[];nb=0
def v(a,S): return a*N+S
def add(l):
    global nb
    for c,x in l: rows.append(nb);cols.append(c);vals.append(x)
    nb+=1
for a in range(n):
    for S in range(N):
        for i in range(m):
            if S>>i&1: continue
            for j in range(i+1,m):
                if S>>j&1: continue
                add([(v(a,S|1<<i|1<<j),1),(v(a,S),1),(v(a,S|1<<i),-1),(v(a,S|1<<j),-1)])
    for i in range(m): add([(v(a,(N-1)^(1<<i)),1),(v(a,N-1),-1)])
R0,C0,V0,NB0=list(rows),list(cols),list(vals),nb
def dp(f,rand):
    """min expected final welfare over tie-breaks; returns value, policy on reachable states, weights of final states"""
    memo={};full=N-1
    def go(st):
        U=0
        for s in st: U|=s
        if U==full: return 0.0
        if st in memo: return memo[st][0]
        tot=0;pol=[];k=0
        for i in range(m):
            if U>>i&1: continue
            k+=1
            g=[f[a][st[a]|1<<i]-f[a][st[a]] for a in range(n)]
            mx=max(g);best=None;ba=None
            for a in range(n):
                if g[a]>=mx-TOL:
                    t=g[a]+go(st[:a]+(st[a]|1<<i,)+st[a+1:])
                    if best is None or t<best-1e-9 or (t<best+1e-9 and rng.random()<rand): best=t;ba=a
            tot+=best;pol.append((i,ba))
        memo[st]=(tot/k,pol);return tot/k
    val=go((0,)*n)
    P={(0,)*n:1.0};seen={};order=[(0,)*n];q=[];fin={}
    lev=P
    for d in range(m):
        nx={}
        for st,p in lev.items():
            q.append((st,memo[st][1]))
            for i,a in memo[st][1]:
                s2=st[:a]+(st[a]|1<<i,)+st[a+1:]
                nx[s2]=nx.get(s2,0)+p/(m-d)
        lev=nx
    return val,q,lev
def lp(q,fin,opt,noise=0):
    r=list(R0);c=list(C0);x=list(V0);b=NB0;seen=set()
    for st,pol in q:
        for i,a in pol:
            for a2 in range(n):
                if a2==a: continue
                key=(a,st[a],a2,st[a2],i)
                if key in seen: continue
                seen.add(key)
                r+= [b]*4; c+=[v(a2,st[a2]|1<<i),v(a2,st[a2]),v(a,st[a]|1<<i),v(a,st[a])]; x+=[1,-1,-1,1]; b+=1
    A=csr_matrix((x,(r,c)),shape=(b,n*N))
    obj=np.zeros(n*N)
    for st,p in fin.items():
        for a in range(n): obj[v(a,st[a])]+=p
    if noise: obj=obj+noise*np.array([rng.random() for _ in range(n*N)])
    e=[0]*(n*N)
    for a in range(n): e[v(a,opt[a])]+=1
    bd=[(0,0) if k%N==0 else (0,None) for k in range(n*N)]
    res=linprog(obj,A_ub=A,b_ub=np.zeros(b),A_eq=csr_matrix([e]),b_eq=[1.],bounds=bd,method='highs')
    if res.status!=0: return None
    return res.x.reshape(n,N)
def randf():
    f=np.zeros((n,N))
    K=rng.randint(2,8);pr=rng.uniform(.15,.7)
    for a in range(n):
        ws=[rng.choice([1,1,1,2,2,3]) for _ in range(K)]
        cov=[sum(1<<k for k in range(K) if rng.random()<pr) for _ in range(m)]
        for S in range(1,N):
            u=0
            for i in range(m):
                if S>>i&1:u|=cov[i]
            f[a][S]=sum(ws[k] for k in range(K) if u>>k&1)
    return f
def val_opt(f,opt): return sum(f[a][opt[a]] for a in range(n))
def descend(f,opt):
    z=val_opt(f,opt)
    if z<1e-9: return 9,f
    f=f/z;best=9;stall=0
    for it in range(60):
        val,q,fin=dp(f,.5)
        g=lp(q,fin,opt,1e-6 if it%3==1 else 0)
        if g is None: return best,f
        if val<best-1e-7: best=val;stall=0
        else:
            stall+=1
            if stall>3: break
        f=g
    return best,f
if __name__=="__main__":
    t0=time.time();G=9;runs=0
    while time.time()-t0<T:
        p=pat or [rng.randrange(n) for _ in range(m)]
        opt=[sum(1<<i for i in range(m) if p[i]==a) for a in range(n)]
        cur,f=descend(randf(),opt);runs+=1;fail=0
        while fail<15 and time.time()-t0<T:
            d=rng.choice([.02,.05,.1,.3]);g=randf();z=val_opt(g,opt)
            if z<1e-9: continue
            w,h=descend((1-d)*f+d*g/z,opt)
            if w<cur-1e-7: cur,f=w,h;fail=0
            else: fail+=1
            if cur<G-1e-7:
                G=cur;print(n,m,"%.6f"%G,p,"t=%.0f"%(time.time()-t0),flush=True);np.save(sys.path[0]+"/best_%d_%d_%d.npy"%(n,m,seed),f)
    print("done",n,m,G,"runs",runs,"iid",1-(1-1/m)**m)
