"""Restricted question: cover by two sets, each a union of adjacency types over 1 or 2 parameter vertices."""
from sat33 import *
F=ctypes.CDLL('/root/lab/tmp/r3/f2.so')
def solveF(A,params,tl):
    t0=time.time(); s=Solver('cadical153'); cnt=[0]
    def new(): cnt[0]+=1; return cnt[0]
    X={}
    for a,b in itertools.combinations(range(n),2):
        if not A[a]>>b&1: X[a,b]=X[b,a]=new()
    E=[e for e in X if e[0]<e[1]]; adj=lambda a,b:(a,b) in X
    lit=lambda a,b,c: X[a,b] if c==0 else -X[a,b]
    dum=new(); s.add_clause([dum]+[X[e] for e in E]); s.add_clause([X[E[0]]]); bad={}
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
    it=0; g=[np.zeros(1<<n,np.uint8) for _ in(0,1)]; P=ctypes.c_void_p; done=set(); buf=np.zeros(6*300000,np.uint32)
    while True:
        if time.time()-t0>tl: return 'TIMEOUT',it
        if not s.solve(): return 'UNSAT',it
        m=s.get_model(); it+=1; nb=[]; C=lambda e:0 if m[X[e]-1]>0 else 1
        for c in(0,1):
            a=np.zeros(n,np.uint32)
            for (x,y),v in X.items():
                if (m[v-1]>0)==(c==0): a[x]|=1<<y
            nb.append(a); lib.goodsets(n,a.ctypes.data_as(P),g[c].ctypes.data_as(P))
        k=F.f2(n,*[z.ctypes.data_as(P) for z in nb+g],params,buf.ctypes.data_as(P),300000)
        if not k: return 'SAT',{e:int(m[X[e]-1]>0) for e in E}
        fnd=[tuple(int(z) for z in buf[6*i:6*i+6]) for i in random.sample(range(k),min(k,500))]
        fnd.sort(key=lambda q:((q[3],q[2]) not in bad)*bin(q[2]).count('1')**2+((q[5],q[4]) not in bad)*bin(q[4]).count('1')**2)
        for u,v,S,c,T,d in fnd[:3]:
            mem=[(u,w) for w in range(n) if adj(u,w)]+[(v,w) for w in range(n) if adj(v,w) and w!=u]*(u!=v)
            for sw in(0,1):
                for h in (G if len(G)<=30 else [G[0]]+random.sample(G,20)):
                    s.add_clause([-lit(h[x],h[y],C((x,y))^sw) for x,y in mem]+[getbad(c^sw,perm(S,h)),getbad(d^sw,perm(T,h))])
if __name__=='__main__':
    par=int(sys.argv[4]); tl=float(sys.argv[5]); L=list(mtf(n)); print(n,par,len(L),flush=True)
    for i,(l,A) in enumerate(L):
        if i%part[1]!=part[0]: continue
        t=time.time(); r,x=solveF(A,par,tl); print(i,l,sorted(bin(a).count('1') for a in A),r,x,'%.1fs'%(time.time()-t),flush=True)
