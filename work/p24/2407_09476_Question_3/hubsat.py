"""SAT search: 3-non-compliant graphs on h hub vertices + m pairwise non-adjacent vertices.
usage: hubsat.py h m [solver]"""
import sys, itertools, time
from pysat.solvers import Solver
h,m=int(sys.argv[1]),int(sys.argv[2]); n=h+m
sv=sys.argv[3] if len(sys.argv)>3 else 'cadical153'
c=0; E={}
for i in range(n):
    for j in range(i):
        if j<h: c+=1; E[i,j]=E[j,i]=c
S=Solver(name=sv)
for T in itertools.combinations(range(n),3):
    for sign in (1,-1):   # sign 1: connected in G needs v non-adjacent to T; -1: complement
        ws=[]
        for v in range(n):
            if v in T: continue
            es=[E.get((v,a)) for a in T]
            if sign==-1 and None in es: continue
            c+=1; ws.append(c)
            for e in es:
                if e: S.add_clause([-c,-sign*e])
        for a in T:
            b,d=[x for x in T if x!=a]
            es=[E.get((a,b)),E.get((a,d))]
            if sign==1 and None in es: continue
            S.add_clause([-sign*e for e in es if e]+ws)
# symmetry: outside rows lexicographically ordered
for x in range(h,n-1):
    p=None
    for a in range(h):
        u,w=E[x,a],E[x+1,a]
        c+=1; q=c   # q true if equal up to a
        S.add_clause(([-p] if p else [])+[u,-w])
        S.add_clause(([-p] if p else [])+[u,w,q]); S.add_clause(([-p] if p else [])+[-u,-w,q])
        p=q
t=time.time(); r=S.solve(); print(h,m,r,round(time.time()-t,1),flush=True)
if r:
    M=set(x for x in S.get_model() if x>0)
    ed=[(i,j) for i in range(n) for j in range(i+1,n) if E.get((i,j)) in M]
    print(n,len(ed),ed)
