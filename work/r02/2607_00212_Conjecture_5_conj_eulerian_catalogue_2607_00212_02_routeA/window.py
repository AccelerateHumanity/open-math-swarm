# Adversary SAT: window of L consecutive visits of an Euler tour; steps + outside.
import sys, itertools, time
from pysat.solvers import Cadical153
def run(L,mm,mutual=False,zeros=True):
    s=Cadical153(); n=[0]
    def nv(): n[0]+=1; return n[0]
    opts=['N',('o',0),('o',1),('o',2)]
    P=[]
    for j in range(L):
        d={o:nv() for o in opts}
        for k in range(L):
            if abs(j-k)>=3: d[k]=nv()
        P.append(d); vs=list(d.values()); s.add_clause(vs)
        for a,b in itertools.combinations(vs,2): s.add_clause([-a,-b])
    for j in range(L):
        for k in range(L):
            if k in P[j]:
                s.add_clause([-P[j][k],-P[k]['N']])
                if mutual: s.add_clause([-P[j][k],P[k][j]])
    for k in range(L):   # injective pointers
        js=[j for j in range(L) if k in P[j]]
        for a,b in itertools.combinations(js,2): s.add_clause([-P[a][k],-P[b][k]])
    cnt=0
    for st in itertools.product((1,-1,0) if zeros else (1,-1),repeat=L-2):
        st=(1,)+st+(1,)
        if (sum(st)-L+mm)%3: continue
        if any(st[j]==0==st[j+1] for j in range(L-1)): continue
        c=[0]
        for x in st: c.append((c[-1]+x)%3)
        miss=[None if st[j]==0 else (3-c[j]-c[j+1]) for j in range(L)]
        cl=[-P[j]['N'] for j in range(L) if st[j]==0]
        for j in range(L-1):
            if st[j]*st[j+1]==-1:
                i=c[j]; assert c[j+2]==i
                b=nv(); cl.append(b)
                for q in (j,j+1):
                    # b -> pointer of q contains i (or none)
                    s.add_clause([-b]+[v for o,v in P[q].items() if o=='N' or (o[1]!=i if isinstance(o,tuple) else miss[o]!=i)])
        s.add_clause(cl); cnt+=1
    r=s.solve(); 
    if r:
        M=set(s.get_model()); return [o for d in P for o,v in d.items() if v in M]
    return None
if __name__=="__main__":
    for mm in (1,2):
        for L in range(9,17):
            t=time.time(); r=run(L,mm); print(mm,L,'SOLVABLE ALWAYS' if r is None else r,round(time.time()-t,1),flush=True)
            if r is None: break
