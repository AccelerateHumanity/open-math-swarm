"""Asymptotic counterexample search. Core digraph (labels A[u], arcs H[u]) contains all pre-terminals; arbitrary mass mu(N) of
source vertices with out-neighbourhood N in the core. Maximise eps such that mu(Z(S))<=c(S^c)-eps', and for every core p and
t in A[p] some S (t not in S) has mu(Z_p(S))>=c(S^c)+eps. eps>0 gives a genuine counterexample after scaling."""
import itertools,sys,random,time
import numpy as np
from scipy.optimize import milp,LinearConstraint,Bounds
pc=lambda x:bin(x).count('1')
def maxflow(N,H,tg,alive,cap):
    m=len(H); N&=alive; tg&=alive
    nxt=[-2]*m; prv=[-2]*m; val=0
    while val<cap:
        par={}; st=[]
        for u in range(m):
            if N>>u&1 and prv[u]!=-1: par[(u,0)]=None; st.append((u,0))
        end=None
        while st:
            x=st.pop(); u,s=x; out=[]
            if s==0:
                if prv[u]==-2: out.append((u,1))
                elif prv[u]>=0: out.append((prv[u],1))
            else:
                if tg>>u&1 and nxt[u]!=-1: end=x;break
                if prv[u]!=-2: out.append((u,0))
                h=H[u]&alive
                while h:
                    v=(h&-h).bit_length()-1; h&=h-1
                    if nxt[u]!=v: out.append((v,0))
            for y in out:
                if y not in par: par[y]=x; st.append(y)
        if end is None: return val
        arcs={(u,nxt[u]) for u in range(m) if nxt[u]!=-2}|{(-1,u) for u in range(m) if prv[u]==-1}
        ch=[end]
        while par[ch[-1]] is not None: ch.append(par[ch[-1]])
        ch=ch[::-1]; arcs.add((-1,ch[0][0])); arcs.add((end[0],-1))
        for a,b in zip(ch,ch[1:]):
            if a[0]!=b[0]:
                if a[1]==1: arcs.add((a[0],b[0]))
                else: arcs.discard((b[0],a[0]))
        nxt=[-2]*m; prv=[-2]*m
        for a,b in arcs:
            if a>=0: nxt[a]=b
            if b>=0: prv[b]=a
        val+=1
    return val
def search(k,A,H,tl=20,cap=None):
    m=len(A); full=(1<<m)-1; F=(1<<k)-1; Ss=range(1,F)
    tg=[sum(1<<u for u in range(m) if A[u]&S) for S in range(F+1)]
    pre=[u for u in range(m) if A[u]]
    for u in range(m):
        if not A[u] and maxflow(H[u],H,tg[F],full&~(1<<u),k)<k: return None
    flat=not any(H)
    cols={}
    for N in range(1,1<<m):
        if pc(N)<k or (cap and pc(N)>cap): continue
        f=(lambda N,S,al: min(k,pc(N&tg[S]&al))) if flat else (lambda N,S,al: maxflow(N,H,tg[S],al,pc(S)))
        if f(N,F,full)<k: continue
        base=[f(N,S,full)<pc(S) for S in Ss]
        row=base[:]
        for p in pre:
            for i,S in enumerate(Ss): row.append(True if base[i] else f(N,S,full&~(1<<p))<pc(S))
        cols.setdefault(tuple(row),N)
    K=list(cols); n=len(K)
    if not n: return None
    M=np.array(K,float).T; nS=len(Ss)
    idx=[(j,p,S,i) for j,p in enumerate(pre) for i,S in enumerate(Ss) if A[p]&~S]
    nb=len(idx); NN=n+k+1+nb; rows=[];lo=[];hi=[]
    cc=np.zeros((nS,k))
    for i,S in enumerate(Ss):
        for t in range(k):
            if not S>>t&1: cc[i,t]=1
        r=np.zeros(NN); r[:n]=M[i]; r[n:n+k]=-cc[i]; rows.append(r);lo.append(-np.inf);hi.append(0)
    for q,(j,p,S,i) in enumerate(idx):
        r=np.zeros(NN); r[:n]=M[nS*(j+1)+i]; r[n:n+k]=-cc[i]; r[n+k]=-1; r[n+k+1+q]=-1.0
        rows.append(r);lo.append(-1.0);hi.append(np.inf)
    r=np.zeros(NN);r[:n]=1;rows.append(r);lo.append(1);hi.append(1)
    r=np.zeros(NN);r[n:n+k]=1;rows.append(r);lo.append(1);hi.append(1)
    for j,p in enumerate(pre):
        for t in range(k):
            if A[p]>>t&1:
                r=np.zeros(NN)
                for q,(j2,_,S,i) in enumerate(idx):
                    if j2==j and not S>>t&1: r[n+k+1+q]=1
                rows.append(r);lo.append(1);hi.append(np.inf)
    c=np.zeros(NN);c[n+k]=-1
    lb=np.zeros(NN);ub=np.ones(NN)
    I=np.zeros(NN);I[n+k+1:]=1
    res=milp(c,constraints=LinearConstraint(np.array(rows),lo,hi),integrality=I,bounds=Bounds(lb,ub),options=dict(time_limit=tl))
    if res.x is None: return 'inf' if res.status==2 else 'time'
    x=res.x
    return -res.fun,x[n:n+k],[(cols[K[i]],round(x[i],4)) for i in range(n) if x[i]>1e-6],[(p,S) for q,(j,p,S,i) in enumerate(idx) if x[n+k+1+q]>.5]
if __name__=='__main__':
    k,m,mode,seed,secs=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],int(sys.argv[4]),float(sys.argv[5])
    R=random.Random(seed); t0=time.time(); cnt={}; seen=set(); F=(1<<k)-1; found=0
    two=[S for S in range(1,F+1) if pc(S)>=2]
    perms=list(itertools.permutations(range(k)))
    gen=None
    if mode=='flat':
        gen=list(itertools.combinations_with_replacement(two,m)); R.shuffle(gen); gen=iter(gen)
    while time.time()-t0<secs:
        if mode=='flat':
            A=next(gen,None)
            if A is None: print('EXHAUSTED');break
            key=min(tuple(sorted(sum(1<<p[i] for i in range(k) if a>>i&1) for a in A)) for p in perms)
            H=[0]*m
        else:
            A=[R.choice(range(1,F+1)) if R.random()<.85 else 0 for _ in range(m)]; d=R.choice([.05,.1,.2,.35])
            H=[sum(1<<v for v in range(m) if v!=u and R.random()<d) for u in range(m)]; key=(tuple(A),tuple(H))
            if any(pc(a)==1 and not h for a,h in zip(A,H)): continue
        if key in seen: continue
        seen.add(key); r=search(k,A,H)
        e=r if not isinstance(r,tuple) else round(r[0],3); cnt[e]=cnt.get(e,0)+1
        if isinstance(r,tuple) and r[0]>1e-6:
            print('FOUND',k,A,H,r,flush=True); found+=1
            if found>=3: break
    print(k,m,mode,seed,len(seen),cnt,flush=True)
