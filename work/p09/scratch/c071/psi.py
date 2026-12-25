# Schur-log-concavity (Conj 7.3) of Psi_G incl. disconnected unions; polys in e_i : dict partition(tuple desc)->coef, signs dropped via (-1)^d
import networkx as nx, itertools, sys, functools
from networkx.generators.atlas import graph_atlas_g
def mul(a,b):
    r={}
    for x,u in a.items():
        for y,v in b.items():
            k=tuple(sorted(x+y,reverse=True)); r[k]=r.get(k,0)+u*v
    return r
def add(a,b,c=1):
    for k,v in b.items():
        t=a.get(k,0)+c*v
        if t: a[k]=t
        else: a.pop(k,None)
@functools.lru_cache(None)
def h(m):
    if m==0: return {():1}
    r={}
    for i in range(1,m+1): add(r,mul({(i,):1},h(m-i)),(-1)**(i-1))
    return r
def psi(G):
    n=G.number_of_nodes(); V=list(G); adj=[sum(1<<V.index(w) for w in G[v]) for v in V]
    N=1<<n
    def conn(S):
        c=S&-S;p=0
        while c!=p:
            p=c
            for i in range(n):
                if c>>i&1: c|=adj[i]&S
        return c==S
    M={};F={0:{0:{():1}}}
    for S in range(1,N):
        low=S&-S;R=S^low;F[S]={};T=R;sz=bin(S).count('1')
        while T:
            T=(T-1)&R;B=T|low
            if B in M:
                for m,q in F[S^B].items(): add(F[S].setdefault(m+1,{}),mul(M[B],q))
        if conn(S):
            if sz==1: M[S]={():1}
            else:
                r={}
                for m,q in F[S].items(): add(r,mul(q,h(m-1)),-1)
                M[S]=r
            F[S][1]=M[S]
    return [{k:v*(-1)**d for k,v in F[N-1].get(n-d,{}).items()} for d in range(n)]
@functools.lru_cache(None)
def schur(lam): # e_lam in Schur basis, transposed shapes (i.e. h_lam)
    r={():1}
    for k in lam:
        q={}
        for mu,c in r.items():
            mu2=mu+(0,)
            def rec(i,left,cur):
                if i==len(mu2):
                    if left==0:
                        t=tuple(x for x in cur if x); q[t]=q.get(t,0)+c
                    return
                cap=left if i==0 else min(left,mu2[i-1]-mu2[i])
                for x in range(cap+1): rec(i+1,left-x,cur+(mu2[i]+x,))
            rec(0,k,())
        r=q
    return r
def check(P):
    n=len(P)
    for d in range(1,n):
        q=mul(P[d],P[d])
        if d+1<n: add(q,mul(P[d-1],P[d+1]),-1)
        s={}
        for lam,c in q.items(): add(s,schur(lam),c)
        mn=min(s.items(),key=lambda t:t[1])
        if mn[1]<0: return d,mn
    return None
def prod(P,Q):
    R=[{} for _ in range(len(P)+len(Q)-1)]
    for i,a in enumerate(P):
        for j,b in enumerate(Q): add(R[i+j],mul(a,b))
    return R
if __name__=="__main__":
    L=[]
    for G in graph_atlas_g():
        if 2<=G.number_of_nodes()<=int(sys.argv[1]) and nx.is_connected(G):
            L.append((nx.to_graph6_bytes(G,header=False).decode().strip(),psi(G)))
    print(len(L)); print(L[1][0],L[1][1])
    for g,P in L:
        c=check(P)
        if c: print('BAD',g,c)
    mx=int(sys.argv[2])
    for k in (2,3,4):
        cnt=0
        for combo in itertools.combinations_with_replacement(L,k):
            if sum(len(x[1])-1 for x in combo)>mx: continue
            Q=combo[0][1]
            for x in combo[1:]: Q=prod(Q,x[1])
            cnt+=1; c=check(Q)
            if c: print('BAD',[x[0] for x in combo],c,flush=True)
        print(k,cnt,flush=True)
