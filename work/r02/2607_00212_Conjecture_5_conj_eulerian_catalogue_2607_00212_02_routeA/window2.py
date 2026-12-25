# as window.py, but the adversary must have a non-constant gap at a prescribed offset
import sys, itertools, time
from pysat.solvers import Cadical153
# gap class of an outside pointer with missing colour x at visit j: x = 2+j+delta-m  (colours e_t = t before/in window, base)
def run(L,mm,off,zeros=True,maxdef=99,ret=False):
    s=Cadical153(); n=[0]
    def nv(): n[0]+=1; return n[0]
    P=[];D=[]
    for j in range(L):
        d={'N':nv()}
        for x in range(3): d[('o',x)]=nv()
        for k in range(L):
            if abs(j-k)>=3: d[k]=nv()
        P.append(d); vs=list(d.values()); s.add_clause(vs)
        for a,b in itertools.combinations(vs,2): s.add_clause([-a,-b])
        D.append({o:('N' if o=='N' else (o[1]-2-j+mm)%3 if isinstance(o,tuple) else (o-j)%3 if o>j else (mm-(j-o))%3) for o in d})
    for j in range(L):
        for k in range(L):
            if k in P[j]: s.add_clause([-P[j][k],-P[k]['N']])
    for k in range(L):
        js=[j for j in range(L) if k in P[j]]
        for a,b in itertools.combinations(js,2): s.add_clause([-P[a][k],-P[b][k]])
    if mm==2: s.add_clause([v for o,v in P[off].items() if D[off][o]!=1])
    else:
        for x in (0,1): s.add_clause([v for q in(off,off+1) for o,v in P[q].items() if D[q][o]!=x])
    pats=[]
    for st in itertools.product((1,-1,0) if zeros else (1,-1),repeat=L-2):
        st=(1,)+st+(1,)
        if (sum(st)-L+mm)%3 or L-st.count(1)>maxdef: continue
        if any(st[j]==0==st[j+1] for j in range(L-1)): continue
        pats.append(st); c=[0]
        for x in st: c.append((c[-1]+x)%3)
        miss=[None if st[j]==0 else (3-c[j]-c[j+1]) for j in range(L)]
        cl=[-P[j]['N'] for j in range(L) if st[j]==0]
        for j in range(L-1):
            if st[j]*st[j+1]==-1:
                i=c[j]; assert c[j+2]==i
                b=nv(); cl.append(b)
                for q in (j,j+1):
                    s.add_clause([-b]+[v for o,v in P[q].items() if o=='N' or (o[1]!=i if isinstance(o,tuple) else miss[o]!=i)])
        s.add_clause(cl)
    r=s.solve()
    if r:
        M=set(s.get_model()); return [(o,D[j][o]) for j,d in enumerate(P) for o,v in d.items() if v in M]
    return None
if __name__=="__main__":
    for md in (2,3,4,5,99):
      for mm in (1,2):
        done=False
        for L in range(5,13):
            for off in range(1,L//2+1):
                t=time.time(); r=run(L,mm,off,maxdef=md)
                if r is None: print('maxdef',md,'m=',mm,'L',L,'off',off,'SOLVED',round(time.time()-t,1),flush=True); done=True;break
            if done: break
        if not done: print('maxdef',md,'m=',mm,'fail',r,flush=True)
