"""Gadget test. F = cubic graph minus a vertex: vertices 0..n-1, edges, 3 legs.
feasible(F, pairs): is there a 3-colouring s.t. each vertex u has an increasing walk in from leg y and
an increasing walk out to leg x for some (y,x) in pairs?  Lazy loop formulas; UNSAT is rigorous (walk relaxation)."""
import networkx as nx, time, sys, random
from pysat.solvers import Solver
def gadget(G,v):
    H=nx.convert_node_labels_to_integers(G) if False else G
    nb=sorted(G[v]); m={u:i for i,u in enumerate([u for u in sorted(G) if u!=v])}
    E=[(m[a],m[b]) for a,b in G.edges if v not in(a,b)]
    return (len(m),E,[m[x] for x in nb])
def subst(G,F,rng=None):
    """replace every vertex of cubic G by the gadget F (leg order: sorted neighbours, or random)"""
    n,E,L=F; R=nx.Graph(); port={}
    for v in G:
        for a,b in E: R.add_edge((v,a),(v,b))
        l=list(L)
        if rng: rng.shuffle(l)
        for u,x in zip(sorted(G[v]),l): port[v,u]=(v,x)
    for u,v in G.edges: R.add_edge(port[u,v],port[v,u])
    return R
def substF(K,v0,F,rng=None):
    """gadget K-v0 with all vertices replaced by F"""
    n,E,L=F; EE=[];port={}; vs=[v for v in sorted(K) if v!=v0]; ix={v:i for i,v in enumerate(vs)}
    for v in vs:
        i=ix[v]*n; EE+=[(i+a,i+b) for a,b in E]; l=list(L)
        if rng: rng.shuffle(l)
        for u,x in zip(sorted(K[v]),l): port[v,u]=i+x
    for u,v in K.edges:
        if v0 not in(u,v): EE.append((port[u,v],port[v,u]))
    return (n*len(vs),EE,[port[u,v0] for u in sorted(K[v0])])
def feasible(F,pairs,legcol=None,through=(),tl=600,verbose=False):
    n,E,L=F; s=Solver('cadical153'); cnt=[0]
    def nv(): cnt[0]+=1; return cnt[0]
    A=[(a,b) for a,b in E]+[(-1-i,L[i]) for i in range(3)]  # leg i from dummy -1-i
    m=len(E); C=[[nv() for _ in range(3)] for _ in A]
    for c in C: s.add_clause(c); [s.add_clause([-c[i],-c[j]]) for i in range(3) for j in range(i)]
    if legcol:
        for i in range(3):
            if legcol[i] is not None: s.add_clause([C[m+i][legcol[i]]])
    else: s.add_clause([C[0][0]])
    inc=[[] for _ in range(n)]
    for e,(a,b) in enumerate(A):
        for w in (a,b):
            if w>=0: inc[w].append(e)
    suc={} # suc[e,f] => col f = col e +1
    for w in range(n):
        for e in inc[w]:
            for f in inc[w]:
                if e!=f:
                    x=nv(); suc[e,f]=x
                    for c in range(3): s.add_clause([-x,-C[e][c],C[f][(c+1)%3]])
    # directed state (e,w): traversing e arriving at w (IN), or (e,w): traversing e leaving from w (OUT)
    ys=sorted({y for y,_ in pairs}|{y for y,_ in through}); xs=sorted({x for _,x in pairs})
    fam=[]; 
    for kind,legs in (('in',ys),('out',xs)):
        for l in legs:
            V={(e,w):nv() for w in range(n) for e in inc[w]}; sup={}
            for (e,w),v in V.items():
                if e==m+l: sup[e,w]=None; continue
                if e>=m: s.add_clause([-v]); sup[e,w]=[]; continue
                a,b=A[e]; o=a if w==b else b; S=[]
                for f in inc[o]:
                    if f==e: continue
                    t=nv(); r=suc[f,e] if kind=='in' else suc[e,f]
                    s.add_clause([-t,V[f,o]]); s.add_clause([-t,r]); S.append((t,(f,o)))
                s.add_clause([-v]+[t for t,_ in S]); sup[e,w]=S
            fam.append((kind,l,V,sup))
    D={(k,l):(V,sup) for k,l,V,sup in fam}
    P={}
    for (k,l),(V,sup) in D.items():
        for w in range(n):
            p=nv(); P[k,l,w]=p; s.add_clause([-p]+[V[e,w] for e in inc[w]])
    for w in range(n):
        cl=[]
        for y,x in pairs:
            q=nv(); s.add_clause([-q,P['in',y,w]]); s.add_clause([-q,P['out',x,w]]); cl.append(q)
        s.add_clause(cl)
    for y,x in through:
        V,_=D['in',y]; w=L[x]; T=[]
        for f in inc[w]:
            if f!=m+x: t=nv(); s.add_clause([-t,V[f,w]]); s.add_clause([-t,suc[f,m+x]]); T.append(t)
        s.add_clause(T)
    t0=time.time(); it=0
    while True:
        it+=1
        if not s.solve(): return None
        M=set(x for x in s.get_model() if x>0); bad=False
        for k,l,V,sup in fam:
            T={z for z,v in V.items() if v in M}; F_=set(); ch=True
            while ch:
                ch=False
                for z in T-F_:
                    if sup[z] is None or any(t in M and p in F_ for t,p in sup[z]): F_.add(z); ch=True
            U=T-F_
            if U:
                bad=True
                # split into weak components
                g=nx.Graph(); g.add_nodes_from(U)
                for z in U:
                    for t,p in sup[z]:
                        if p in U: g.add_edge(z,p)
                for comp in nx.connected_components(g):
                    ext=[t for z in comp for t,p in sup[z] if p not in comp]
                    for z in comp: s.add_clause([-V[z]]+ext)
        if not bad: return [next(c for c in range(3) if C[e][c] in M) for e in range(len(A))]
        if time.time()-t0>tl: return 'TIMEOUT'
ALL=[(y,x) for y in range(3) for x in range(3) if x!=y]
def Ssets(F,tl=60):
    """for each ordered leg pair (A in, B out): which differences col(B)-col(A) are possible (off / pass)"""
    out={}
    for y,x in ALL:
        r=[]
        for thr in ((),((y,x),)):
            q=''
            for d in range(3):
                lc=[None]*3; lc[y]=0; lc[x]=d
                z=feasible(F,[(y,x)],lc,thr,tl); q+= '.' if z is None else ('?' if z=='TIMEOUT' else str(d))
            r.append(q)
        out[y,x]=tuple(r)
    return out
if __name__=='__main__':
    K={'K4':nx.complete_graph(4),'K33':nx.complete_bipartite_graph(3,3),'PR':nx.circular_ladder_graph(3),'Q3':nx.convert_node_labels_to_integers(nx.cubical_graph()),'PET':nx.petersen_graph()}
    for name in sys.argv[1:]:
        F=None
        for t in name.split('.'):
            F=gadget(K[t],0) if F is None else substF(K[t],0,F)
        t0=time.time(); r=feasible(F,ALL); print(name,F[0],'final ok' if r and r!='TIMEOUT' else r,round(time.time()-t0,1),flush=True)
        if F[0]<100: print('  (off,pass)',Ssets(F),round(time.time()-t0,1),flush=True)
