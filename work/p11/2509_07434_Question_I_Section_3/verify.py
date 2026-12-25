# Independent exact checks for the writeup (no solver).
from fractions import Fraction as Fr
import itertools, networkx as nx
T=[(i,j) for i in range(2,6) for j in range(i,6)]
def psi(e,f):
    a=lambda x:Fr(1,x[0])+Fr(1,x[1]); p=lambda x:x[0]*x[1]
    return p(e)*a(f)+p(f)*a(e)-sum(e)-sum(f)
print("30*Psi(k,25), 30*Psi(k,33):",{k:(str(30*psi(k,(2,5))),str(30*psi(k,(3,3)))) for k in T})
print("negative pairs:",[(e,f,str(psi(e,f))) for e,f in itertools.combinations_with_replacement(T,2) if psi(e,f)<0])
# Full enumeration of tables with order <=N, m*M1>n*M2, both link conditions.
# Uses only: violation => ab > P a + R b (a=x25,b=x33), and 21a+20b+30*sum(w t)<=30N.
def enum(N):
    K=[k for k in T if k not in((2,5),(3,3))]
    P=[int(60*psi(k,(2,5))) for k in K]; R=[int(60*psi(k,(3,3))) for k in K]
    W=[int(60*(Fr(1,k[0])+Fr(1,k[1]))) for k in K]
    out=[];cnt=0
    for a in range(1,10*N//7+1):
        for b in range(1,(60*N-42*a)//40+1):
            cap=2*a*b; room=60*N-42*a-40*b
            cs=[P[i]*a+R[i]*b for i in range(8)]
            def rec(i,cap,room,t):
                nonlocal cnt
                if i==8:
                    cnt+=1
                    x=dict(zip(K,t)); x[2,5]=a; x[3,3]=b
                    if x[2,3]+x[2,4]+x[3,5]+x[4,5]==0 or x[2,3]+x[3,4]+x[3,5]==0: return
                    n={}
                    for d in range(2,6):
                        s=sum(v*((k[0]==d)+(k[1]==d)) for k,v in x.items())
                        if s%d: return
                        n[d]=s//d
                    o=sum(n.values()); m=sum(x.values())
                    M1=sum(d*d*n[d] for d in n); M2=sum(k[0]*k[1]*v for k,v in x.items())
                    if o<=N and m*M1>o*M2: out.append((o,n,{k:v for k,v in x.items() if v},m*M1-o*M2))
                    return
                q=0
                while q*cs[i]<cap and q*W[i]<=room:
                    rec(i+1,cap-q*cs[i],room-q*W[i],t+[q]); q+=1
            rec(0,cap,room,[])
    return cnt,sorted(out,key=str)
for N in (45,46,47): print(N,enum(N))
# explicit graph on 46 vertices
E=set()
F=[('F',i) for i in range(7)]
# multigraph on 7 fives: 7-cycle with jumps 1,2 (4-regular, 14 edges), plus 3 extra edges, each subdivided; remaining slot -> pendant two
ed=[(i,(i+1)%7) for i in range(7)]+[(i,(i+2)%7) for i in range(7)]+[(0,3),(1,4),(2,5)]
for k,(u,v) in enumerate(ed): E|={(('T',k),F[u]),(('T',k),F[v])}
E|={(('T',17),F[6]),(('T',17),('C',0))}
# threes: 0 has degree 2 inside; cycle on 21 plus matching on 1..20
E|={(('C',i),('C',(i+1)%21)) for i in range(21)}|{(('C',i),('C',i+10)) for i in range(1,11)}
G=nx.Graph(); G.add_edges_from(E)
o=list(nx.bfs_tree(G,F[0])); G=nx.relabel_nodes(G,{v:i for i,v in enumerate(o)})
d=dict(G.degree()); n=len(G); m=G.size()
M1=sum(x*x for x in d.values()); M2=sum(d[u]*d[v] for u,v in G.edges())
print(n,m,M1,M2,m*M1-n*M2,nx.is_connected(G),sorted(d.values()))
par=[0]+[min(G[v]) for v in range(1,n)]; assert all(par[v]<v for v in range(1,n))
el=sorted(tuple(sorted(e)) for e in G.edges()); print("edges",el); print("par",par)
print("masks",[sum(1<<u for u in G[v]) for v in range(n)]); print("deg",[d[v] for v in range(n)])
