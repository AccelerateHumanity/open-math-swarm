# R closed trail, r=mm mod 3, window with visit `off` = joker (its other visit lies on a separate circuit whose missing colour is ours to choose)
import itertools,time,sys
from pysat.solvers import Cadical153
def run(L,mm,off,const=False,noN=False):
    s=Cadical153(); n=[0]
    def nv(): n[0]+=1; return n[0]
    P=[];D=[]
    for j in range(L):
        d={}
        if j==off: P.append(d);D.append({});continue
        d['N']=nv()
        for x in range(3): d[('o',x)]=nv()
        for k in range(L):
            if abs(j-k)>=3 and k!=off: d[k]=nv()
        P.append(d); vs=list(d.values()); s.add_clause(vs)
        for a,b in itertools.combinations(vs,2): s.add_clause([-a,-b])
        if noN: s.add_clause([-d['N']])
        dd={o:('N' if o=='N' else (o[1]-2-j+mm)%3 if isinstance(o,tuple) else (o-j)%3 if o>j else (mm-(j-o))%3) for o in d}; D.append(dd)
        if const:
            s.add_clause([v for o,v in d.items() if dd[o]==1])
    for j in range(L):
        for k in range(L):
            if k in P[j]: s.add_clause([-P[j][k],-P[k]['N']])
    for k in range(L):
        js=[j for j in range(L) if k in P[j]]
        for a,b in itertools.combinations(js,2): s.add_clause([-P[a][k],-P[b][k]])
    for st in itertools.product((1,-1,0),repeat=L-2):
        st=(1,)+st+(1,)
        if (sum(st)-L+mm)%3 or st[off]==0: continue
        if any(st[j]==0==st[j+1] for j in range(L-1)): continue
        c=[0]
        for x in st: c.append((c[-1]+x)%3)
        miss=[None if st[j]==0 else (3-c[j]-c[j+1]) for j in range(L)]
        for J in range(3):
            cl=[-P[j]['N'] for j in range(L) if st[j]==0]
            for j in range(L-1):
                if st[j]*st[j+1]==-1:
                    i=c[j]
                    if off in(j,j+1) and J==i: continue
                    b=nv(); cl.append(b)
                    for q in (j,j+1):
                        if q!=off: s.add_clause([-b]+[v for o,v in P[q].items() if o=='N' or (o[1]!=i if isinstance(o,tuple) else miss[o]!=i)])
            s.add_clause(cl)
    if s.solve():
        M=set(s.get_model()); return [(o,D[j][o]) for j,d in enumerate(P) for o,v in d.items() if v in M]
if __name__=="__main__":
  for const,noN in((True,False),(False,True),(False,False)):
    for L in range(5,12):
        res=[]
        for off in range(1,L//2+1):
            r=run(L,2,off,const,noN); res.append('SOLVED' if r is None else r)
        print(const,noN,L,['S' if x=='SOLVED' else 'f' for x in res],[x for x in res if x!='SOLVED'][-1:],flush=True)
        if 'SOLVED' in res: break
