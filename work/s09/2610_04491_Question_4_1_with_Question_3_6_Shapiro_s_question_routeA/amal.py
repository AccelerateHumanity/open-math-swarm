"""G = amalgam acting freely with k orbits on a geodetic connected graph (k=1: Question 4.1).
usage: amal.py group k ballSyllables Dstart conn time"""
from geo import *
name,k,n,D,conn=sys.argv[1],*map(int,sys.argv[2:6])
def run(D):
    G={'C4D3':C4D3,'D3D3':D3D3}[name]()
    V=G.ball(n); t=time.time(); s=Search(G,k,V,D)
    print(name,'k',k,'ball',n,'|V|',len(V),'evars',len(s.vars),'D',D,'vars',s.n,'cl',s.ncl,round(time.time()-t),flush=True)
    # connectivity: generators within graph distance conn of (1,0) -- in terms of level conn (<=D); else CEGAR
    gens=[G.rmulf(G.one,f,x) for f in (0,1) for x in range(1,len(G.T[f]))]
    if conn:
        L=s.R[0][min(conn,D)]
        for g in gens:
            if (g,0) in L: s.cl([L[(g,0)]])
            else: s.cl([])
        for j in range(1,k): s.cl([L[(G.one,j)]])
    it=0
    while s.S.solve():
        it+=1; E=s.model()
        r=check(G,k,E,40 if k*len(E)<8 else 16)
        print('CAND size',len(E),'fails at',r,'it',it,round(time.time()-t),E if len(E)<9 else '',flush=True)
        if r is None: print('HIT!!!',E); sys.exit()
        return r
    print('UNSAT',name,'k',k,'ball',n,'D',D,'conn',conn,round(time.time()-t),flush=True); return None
while D:
    D=run(D)
