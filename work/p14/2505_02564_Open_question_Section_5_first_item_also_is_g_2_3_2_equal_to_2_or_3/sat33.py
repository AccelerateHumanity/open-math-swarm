"""For every maximal triangle-free graph H on n vertices (complement of G), decide by lazy SAT
whether G=H^c has a red/blue colouring without a (3,3)-cover."""
import sys, subprocess, ctypes, numpy as np, itertools, time, random, networkx as nx
from pysat.solvers import Solver
lib=ctypes.CDLL('/root/lab/tmp/r3/cover.so')
n=int(sys.argv[1]); part=(int(sys.argv[2]),int(sys.argv[3])) if len(sys.argv)>3 else (0,1)
V=(1<<n)-1
def mtf(n):
    for l in subprocess.run(['nauty-geng','-ctq',str(n)],capture_output=True,text=True).stdout.split():
        H=nx.from_graph6_bytes(l.encode()); A=[0]*n
        for a,b in H.edges: A[a]|=1<<b;A[b]|=1<<a
        if all(A[a]>>b&1 or A[a]&A[b] for a,b in itertools.combinations(range(n),2)) and not nx.is_bipartite(H): yield l,A
def auts(A):
    H=nx.Graph(); H.add_nodes_from(range(n)); H.add_edges_from((a,b) for a in range(n) for b in range(a) if A[a]>>b&1)
    gm=nx.isomorphism.GraphMatcher(H,H); return [tuple(m[i] for i in range(n)) for m in itertools.islice(gm.isomorphisms_iter(),400)]
def solve(A,tl=1e9):
    t0=time.time()
    s=Solver('cadical153'); cnt=[0]
    def new(): cnt[0]+=1; return cnt[0]
    X={}
    for a,b in itertools.combinations(range(n),2):
        if not A[a]>>b&1: X[a,b]=X[b,a]=new()
    E=[e for e in X if e[0]<e[1]]
    adj=lambda a,b:(a,b) in X
    lit=lambda a,b,c: X[a,b] if c==0 else -X[a,b]
    s.add_clause([X[E[0]]])
    # double stars (and stars): out[c][e][t] -> t outside double star with base e of colour c
    out={}
    for c in (0,1):
        for u,v in E:
            for t in range(n):
                if t in(u,v): continue
                o=new(); out[c,(u,v),t]=o
                for w in(u,v):
                    if adj(w,t): s.add_clause([-o,-lit(w,t,c)])
    for c in (0,1):
        for d in (0,1):
            for e in E:
                for f in E:
                    if (c,e)>(d,f): continue
                    if e==f and c!=d: continue
                    cl=[-lit(*e,c),-lit(*f,d)] if (c,e)!=(d,f) else [-lit(*e,c)]
                    ts=[t for t in range(n) if t not in e and t not in f]
                    if not ts: s.add_clause(cl);continue
                    # y_t -> out both
                    for t in ts:
                        if e==f: cl.append(out[c,e,t]);continue
                        y=new(); s.add_clause([-y,out[c,e,t]]); s.add_clause([-y,out[d,f,t]]); cl.append(y)
                    s.add_clause(cl)
    bad={}
    def getbad(c,S):
        if (c,S) in bad: return bad[c,S]
        vs=[i for i in range(n) if S>>i&1]
        b=new(); bad[c,S]=b; cl=[-b]
        for u,v in itertools.combinations(vs,2):
            f=new(); cl.append(f)
            if adj(u,v): s.add_clause([-f,-lit(u,v,c)])
            for w in vs:
                if w in(u,v) or not adj(u,w): continue
                if adj(w,v): s.add_clause([-f,-lit(u,w,c),-lit(w,v,c)])
                for z in vs:
                    if z in(u,v,w) or not adj(w,z) or not adj(z,v): continue
                    s.add_clause([-f,-lit(u,w,c),-lit(w,z,c),-lit(z,v,c)])
        s.add_clause(cl); return b
    G=auts(A); perm=lambda S,g: sum(1<<g[i] for i in range(n) if S>>i&1)
    done=set(); it=0; g=[np.zeros(1<<n,np.uint8) for _ in(0,1)]; buf=np.zeros(4*200000,np.uint32)
    P=ctypes.c_void_p
    while True:
        if time.time()-t0>tl: return 'TIMEOUT',it
        if not s.solve(): return 'UNSAT',it
        m=s.get_model(); it+=1
        for c in(0,1):
            a=np.zeros(n,np.uint32)
            for (x,y),v in X.items():
                if (m[v-1]>0)==(c==0): a[x]|=1<<y
            lib.goodsets(n,a.ctypes.data_as(P),g[c].ctypes.data_as(P))
        k=lib.covers(n,g[0].ctypes.data_as(P),g[1].ctypes.data_as(P),buf.ctypes.data_as(P),200000)
        if k==0: return 'SAT',{e:int(m[X[e]-1]>0) for e in E}
        cov=[tuple(int(z) for z in buf[4*i:4*i+4]) for i in random.sample(range(k),min(k,400))]
        # prefer sets already encoded, then small sum of sizes (few pairs)
        cov.sort(key=lambda q:((q[1],q[0]) not in bad)*bin(q[0]).count('1')**2+((q[3],q[2]) not in bad)*bin(q[2]).count('1')**2)
        S,c,T,d=cov[0]
        for sw in (0,1):
            for h in (G if len(G)<=60 else [G[0]]+random.sample(G,40)):
                q=(perm(S,h),c^sw,perm(T,h),d^sw)
                if q in done: continue
                done.add(q); s.add_clause([getbad(q[1],q[0]),getbad(q[3],q[2])])
if __name__=='__main__':
    L=list(mtf(n)); print(n,'graphs',len(L),flush=True)
    for i,(l,A) in enumerate(L):
        if i%part[1]!=part[0]: continue
        t=time.time(); r,x=solve(A); print(i,l,sorted(bin(a).count('1') for a in A),r,x,'%.1fs'%(time.time()-t),flush=True)
