"""Counterexample search. Fix a 'core' digraph (all pre-terminals lie in it); add any number w_N of
source vertices with out-neighbourhood N inside the core. For a fixed core the whole question
(condition holds, every contraction fails) is an integer program in w, c and the choice of violated set."""
import sys,random,time,itertools
from ortools.sat.python import cp_model
def flow(N,H,tgt,alive,cap):
    """max number of vertex-disjoint paths from vertices of N to tgt inside alive (bitmasks); H[u] out-masks"""
    N&=alive; tgt&=alive
    nxt={};prv={}   # path structure: nxt[u]= next vertex or -1 ; prv[u]= previous or -1 (source)
    val=0
    while val<cap:
        # nodes: (u,0)=in, (u,1)=out
        par={}; st=[]
        for u in range(len(H)):
            if N>>u&1 and not (u in prv and prv[u]==-1):
                par[(u,0)]=None; st.append((u,0))
        end=None
        while st:
            x=st.pop(); u,s=x; out=[]
            if s==0:
                if u not in nxt: out.append((u,1))
                elif prv[u]!=-1: out.append((prv[u],1))   # cancel arc prv->u
            else:
                if tgt>>u&1 and not(u in nxt and nxt[u]==-1): end=x;break
                if u in nxt: out.append((u,0))
                for v in range(len(H)):
                    if H[u]>>v&1 and alive>>v&1 and nxt.get(u)!=v: out.append((v,0))
            for y in out:
                if y not in par: par[y]=x; st.append(y)
        if end is None: return val
        # arcs set
        arcs=set((a,b) for a,b in nxt.items())|set((-1,b) for b,a in prv.items() if a==-1)
        ch=[end]
        while par[ch[-1]] is not None: ch.append(par[ch[-1]])
        ch=ch[::-1]
        arcs.add((-1,ch[0][0])); arcs.add((end[0],-1))
        for a,b in zip(ch,ch[1:]):
            if a[0]!=b[0]:
                if a[1]==1: arcs.add((a[0],b[0]))
                else: arcs.discard((b[0],a[0]))
        nxt={a:b for a,b in arcs if a!=-1}; prv={b:a for a,b in arcs if b!=-1}
        val+=1
    return val
def analyse(k,H,A):
    m=len(H); full=(1<<m)-1; Ss=range(1,1<<k)
    tg={S:sum(1<<u for u in range(m) if A[u]&S) for S in Ss}
    core={}
    for q in range(-1,m):
        al=full&~(1<<q) if q>=0 else full
        for u in range(m):
            for S in Ss:
                core[q,u,S]= u!=q and (bool(A[u]&S) or flow(H[u],H,tg[S],al&~(1<<u),bin(S).count('1'))>=bin(S).count('1'))
    return tg,core
def types(k,H,tg,minimal=True):
    m=len(H); full=(1<<m)-1; Ss=range(1,1<<k); T={}
    for N in range(1,1<<m):
        if bin(N).count('1')<k: continue
        if flow(N,H,tg[(1<<k)-1],full,k)<k: continue
        sig=tuple(frozenset(S for S in Ss if flow(N,H,tg[S],full&~(1<<q) if q>=0 else full,bin(S).count('1'))>=bin(S).count('1')) for q in range(-1,m))
        T.setdefault(sig,N)
    return T
def solve(k,H,A,W=60,tl=20):
    m=len(H); Ss=range(1,1<<k); F=(1<<k)-1
    tg,core=analyse(k,H,A)
    if not all(core[-1,u,F] for u in range(m)): return None
    T=types(k,H,tg)
    M=cp_model.CpModel(); w={s:M.NewIntVar(0,W,'') for s in T}
    c=[M.NewIntVar(0,W*4,'') for _ in range(k)]
    M.Add(sum(c)==m+sum(w.values()))
    def L(q,S): return sum(1 for u in range(m) if core[q,u,S])+sum(w[s] for s in T if S in s[q+1])
    def C(S): return sum(c[i] for i in range(k) if S>>i&1)
    for i in range(k): M.Add(c[i]>=1)
    for S in Ss:
        if S!=F: M.Add(L(-1,S)>=C(S))
    B={}
    for p in range(m):
        for S in Ss:
            if S!=F and not (A[p]&~S)==0:
                b=M.NewBoolVar('');B[p,S]=b; M.Add(L(p,S)<=C(S)-1).OnlyEnforceIf(b)
        for t in range(k):
            if A[p]>>t&1: M.AddBoolOr([B[p,S] for S in Ss if (p,S) in B and not S>>t&1])
    s=cp_model.CpSolver(); s.parameters.num_workers=1; s.parameters.max_time_in_seconds=tl
    r=s.Solve(M)
    if r in(cp_model.OPTIMAL,cp_model.FEASIBLE):
        return ('SAT',[s.Value(x) for x in c],{T[q]:s.Value(w[q]) for q in T if s.Value(w[q])})
    return 'UNSAT' if r==cp_model.INFEASIBLE else 'UNKNOWN'
if __name__=='__main__':
    k,m,mode,seed,secs=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],int(sys.argv[4]),float(sys.argv[5])
    R=random.Random(seed); t0=time.time(); cnt={}; seen=set()
    while time.time()-t0<secs:
        A=[]
        for _ in range(m):
            r=R.random()
            if mode=='deep' and r<.25: A.append(0)
            else: A.append(R.choice([S for S in range(1,1<<k) if mode=='deep' or S&(S-1)]))
        A.sort()
        d=0 if mode=='flat' else R.choice([.1,.2,.35])
        H=[sum(1<<v for v in range(m) if v!=u and R.random()<d) for u in range(m)]
        key=(tuple(A),tuple(H))
        if key in seen:
            cnt['dup']=cnt.get('dup',0)+1
            if cnt['dup']>3000: break
            continue
        seen.add(key)
        r=solve(k,H,A); n=r if not isinstance(r,tuple) else 'SAT'
        cnt[n]=cnt.get(n,0)+1
        if n=='SAT': print('FOUND',k,H,A,r,flush=True); break
    print(k,m,mode,seed,cnt,flush=True)
