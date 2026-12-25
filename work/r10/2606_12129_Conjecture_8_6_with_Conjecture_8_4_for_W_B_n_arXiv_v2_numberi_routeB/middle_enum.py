import sys
from common import *
from pysat.solvers import Solver
def enum(elts,n):
    up,L=covers(elts,n); var={}
    for w in elts:
        for v,weak in up[w].items():
            if not weak: var[(w,v)]=len(var)+1
    aux=[len(var)]; S=Solver(name='cadical153' if False else 'glucose4')
    def lit(a,b): return True if up[a][b] else var[(a,b)]
    lo={w:{} for w in elts}
    for w in elts:
        for v in up[w]: lo[v][w]=up[w][v]
    for table,l in ((up,lambda u,a:lit(u,a)),(lo,lambda u,a:lit(a,u))):
        for u in elts:
            for a,b in combinations(table[u],2):
                pre=[-x for x in (l(u,a),l(u,b)) if x is not True]
                ts=[]
                for w in set(table[a])&set(table[b]):
                    c=[x for x in (l(a,w),l(b,w)) if x is not True]
                    if len(c)==1: ts.append(c[0])
                    elif not c: ts.append(None)
                    else:
                        aux[0]+=1; t=aux[0]; ts.append(t)
                        S.add_clause([-t,c[0]]);S.add_clause([-t,c[1]]);S.add_clause([t,-c[0],-c[1]])
                if None not in ts: S.add_clause(pre+ts)
                for x,y in combinations(ts,2): S.add_clause(pre+[-z for z in (x,y) if z is not None])
    res=[]
    while S.solve():
        M=S.get_model(); M=set(x for x in M if x>0)
        S.add_clause([-v if v in M else v for v in var.values()] or [])
        E={w:[v for v in up[w] if up[w][v] or var[(w,v)] in M] for w in elts}
        res.append(E)
        if not var: break
    return res,L
def splits(elts,E,n,m):
    # product order of classes/inner parts <=> covers change exactly one factor and conversely (count check through ideals)
    G=set(elts); prodE=0
    byc={}
    def key(w): return cls(w,m)
    def inner(w): # element w_J, via w = w_J * std(cls w)
        s=std(cls(w,m),m); d={}
        for a,b in zip(s,w): d[a]=b; d[-a]=-b
        return tuple(d[i] for i in range(1,n+1))
    id_=tuple(range(1,n+1)); lookup={(inner(w),key(w)):w for w in elts}
    J={(a,b) for a in elts for b in E[a] if key(a)==key(id_)==key(b)}
    Q={(key(a),key(b)) for a in elts for b in E[a] if inner(a)==id_==inner(b)}
    for a in elts:
        A=(inner(a),key(a)); want=set()
        for (x,y) in J:
            if x==A[0]: want.add(lookup[(y,A[1])])
        for (x,y) in Q:
            if x==A[1]: want.add(lookup[(A[0],y)])
        if want!=set(E[a]): return False
    return True
if __name__=='__main__':
    for n in map(int,sys.argv[1:]):
        el=group(n); res,L=enum(el,n)
        good=[E for E in res if is_distributive(el,E,L)]
        print('B',n,'rhombus solutions',len(res),'distributive',len(good),'split positions m:',sorted(tuple(m for m in range(n) if splits(el,E,n,m)) for E in good),flush=True)
