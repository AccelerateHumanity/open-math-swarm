"""E8, theta = highest root.  Looks for a 2-closed A in Phi+ not containing theta such that for each chosen dominant
weight lam (given by fundamental coordinates) lam descends to s_theta(lam) through steps mu -> mu-(mu,a)a, a in A, (mu,a)>0.
Every increasing path e -> s_theta with labels in A gives such descents.  UNSAT => theta is never in br(A)."""
import sys,time
from pysat.solvers import Cadical153
n=8; edges=[(0,2),(2,3),(1,3),(3,4),(4,5),(5,6),(6,7)]
C=[[2*(i==j) for j in range(n)] for i in range(n)]
for i,j in edges: C[i][j]=C[j][i]=-1
S={tuple(int(i==j) for j in range(n)) for i in range(n)}; td=list(S)
while td:
    x=td.pop()
    for i in range(n):
        y=list(x); y[i]-=sum(x[j]*C[j][i] for j in range(n)); y=tuple(y)
        if min(y)>=0 and y not in S: S.add(y); td.append(y)
R=sorted(S,key=lambda x:(sum(x),x)); assert len(R)==120
th=R[-1]; idx={r:i+1 for i,r in enumerate(R)}
F={r:tuple(sum(r[j]*C[j][i] for j in range(n)) for i in range(n)) for r in R}
def build(s,k,lam,labels):
    c=sum(a*b for a,b in zip(lam,th)); tgt=tuple(x-c*y for x,y in zip(lam,F[th]))
    down={}; st=[lam]; down[lam]=None
    while st:
        m=st.pop(); L=[]
        for r in labels:
            p=sum(a*b for a,b in zip(m,r))
            if p>0:
                u=tuple(a-p*b for a,b in zip(m,F[r])); L.append((r,u))
                if u not in down: down[u]=None; st.append(u)
        down[m]=L
    up={}
    for m,L in down.items():
        for r,u in L: up.setdefault(u,[]).append((r,m))
    node={}; st=[tgt]; k+=1; node[tgt]=k
    while st:
        u=st.pop()
        for r,m in up.get(u,[]):
            if m not in node: k+=1; node[m]=k; st.append(m)
    s.add_clause([node[tgt]]); ne=0
    for u,v in node.items():
        if u==lam: continue
        cl=[-v]
        for r,m in up.get(u,[]):
            k+=1; ne+=1; s.add_clause([-k,idx[r]]); s.add_clause([-k,node[m]]); cl.append(k)
        s.add_clause(cl)
    print("weight",lam,"c",c,"nodes",len(node),"edges",ne,flush=True)
    return k
def main(weights):
    s=Cadical153(); k=120; s.add_clause([-idx[th]])
    for x in R:
        for y in R:
            if x<y:
                z=tuple(a+b for a,b in zip(x,y))
                if z in idx: s.add_clause([-idx[x],-idx[y],idx[z]])
    for w in weights: k=build(s,k,w,R[:-1])
    t=time.time(); r=s.solve(); print("SAT" if r else "UNSAT","%.1fs"%(time.time()-t),flush=True)
    if r:
        m=s.get_model(); A=[x for x in R if m[idx[x]-1]>0]; print(len(A),["".join(map(str,x)) for x in A]); return A
if __name__=="__main__":
    main([tuple(map(int,a)) for a in sys.argv[1:]])
