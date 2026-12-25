"""Restricted question: is there a cover (S,T) with S a monochromatic star (mode A) or double star (mode B), T any good set?"""
import sys, ctypes, numpy as np, itertools, time, random
import sat33 as Z
from sat33 import *
def solveR(A,mode,verbose=False):
    s=Solver('cadical153'); cnt=[0]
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
    it=0; g=[np.zeros(1<<n,np.uint8) for _ in(0,1)]; P=ctypes.c_void_p; done=set()
    while True:
        if not s.solve(): return 'UNSAT',it
        m=s.get_model(); it+=1; good=[]; nb=[]
        for c in(0,1):
            a=np.zeros(n,np.uint32)
            for (x,y),v in X.items():
                if (m[v-1]>0)==(c==0): a[x]|=1<<y
            nb.append([int(a[i])|1<<i for i in range(n)])
            lib.goodsets(n,a.ctypes.data_as(P),g[c].ctypes.data_as(P))
            good.append(np.nonzero(g[c])[0])
        # centres
        cen=[]
        for c in (0,1):
            for u in range(n): cen.append((c,(u,),nb[c][u]))
            if mode=='B':
                for u,v in E:
                    if nb[c][u]>>v&1: cen.append((c,(u,v),nb[c][u]|nb[c][v]))
        found=[]
        for c,us,S in cen:
            for d in (0,1):
                R=V&~S; q=good[d][(good[d]&R)==R]
                for T in random.sample(list(q),min(len(q),20)): found.append((c,us,S,d,int(T)))
        if not found: return 'SAT',{e:int(m[X[e]-1]>0) for e in E}
        found.sort(key=lambda q:((q[3],q[4]) not in bad)*bin(q[4]).count('1')*10+n-bin(q[4]).count('1'))
        for c,us,S,d,T in found[:3]:
            for sw in(0,1):
                for h in (G if len(G)<=60 else [G[0]]+random.sample(G,40)):
                    us2=tuple(h[u] for u in us); T2=perm(T,h); R2=V&~T2; key=(c^sw,tuple(sorted(us2)),d^sw,T2)
                    if key in done: continue
                    done.add(key); cc=c^sw; cl=[getbad(d^sw,T2)]
                    if len(us2)==1:
                        cl+=[-lit(us2[0],r,cc) for r in range(n) if R2>>r&1 and r!=us2[0]] 
                    else:
                        u,v=us2; cl.append(-lit(u,v,cc))
                        for r in range(n):
                            if R2>>r&1 and r not in us2:
                                o=new() # o true whenever r attached to u or v ; o false forces out
                                for w in us2:
                                    if adj(w,r): s.add_clause([o,-lit(w,r,cc)])
                                o2=new()
                                # clause needs literal 'r out': o2 -> r not adjacent in cc to either
                                for w in us2:
                                    if adj(w,r): s.add_clause([-o2,-lit(w,r,cc)])
                                cl.append(o2)
                    s.add_clause(cl)
if __name__=='__main__':
    mode=sys.argv[4]; L=list(mtf(n)); print(n,mode,len(L),flush=True)
    for i,(l,A) in enumerate(L):
        if i%part[1]!=part[0]: continue
        t=time.time(); r,x=solveR(A,mode); print(i,l,sorted(bin(a).count('1') for a in A),r,x,'%.1fs'%(time.time()-t),flush=True)
