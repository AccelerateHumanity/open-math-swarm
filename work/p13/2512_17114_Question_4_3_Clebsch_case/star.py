# CEGAR over real weights c>=0; certificates = disjoint "stars" of non-adjacent (in C) pairs.
#  up star  (t; L): sum c(L) <= c_t, saturates L ;  down star (t; L): c_t <= sum c(L), saturates t
import itertools, time, sys
from fractions import Fraction
from collections import Counter
from ortools.sat.python import cp_model
import z3
E=[1,2,4,8,15]
adj=lambda x,y:(x^y) in E
V=range(16)
ADJ=[(x,y) for x in V for y in V if x!=y and not adj(x,y)]
dual={(x,y):tuple(z for z in V if adj(z,x) and adj(z,y)) for x,y in ADJ}
auts=[]
for pi in itertools.permutations(E):
    lin=[0]*16
    for x in V:
        for i in range(4):
            if x>>i&1: lin[x]^=pi[i]
    for t in V: auts.append([v^t for v in lin])
def find(c,tl=60):
    m=cp_model.CpModel()
    a={(t,l):m.NewBoolVar('') for t,l in ADJ if c[t]>0 and c[l]>0}
    up=[m.NewBoolVar('') for _ in V]; dn=[m.NewBoolVar('') for _ in V]
    leaf=[]
    for x in V:
        L=[a[t,x] for t in V if (t,x) in a]
        m.Add(sum(L)+up[x]+dn[x]<=1); leaf.append(sum(L) if L else 0)
    satl={}
    for (t,l),v in a.items():
        m.Add(up[t]+dn[t]>=v)
        w=m.NewBoolVar(''); m.Add(w<=v); m.Add(w<=up[t]); m.Add(w>=v+up[t]-1); satl[t,l]=w
    for t in V:
        s=sum(c[l]*a[t,l] for l in V if (t,l) in a)
        m.Add(s<=c[t]).OnlyEnforceIf(up[t]); m.Add(s>=c[t]).OnlyEnforceIf(dn[t])
    for (t,l),v in a.items():
        for u in dual[t,l]:
            if c[u]>0: m.Add(dn[u]+sum(satl[t2,u] for t2 in V if (t2,u) in satl)>=v)
    m.Add(sum(a.values())>=1)
    m.Minimize(sum(a.values()))
    s=cp_model.CpSolver(); s.parameters.num_workers=1; s.parameters.max_time_in_seconds=tl
    r=s.Solve(m)
    if r==cp_model.INFEASIBLE: return None
    assert r in(cp_model.OPTIMAL,cp_model.FEASIBLE)
    st=[]
    for t in V:
        L=tuple(l for l in V if (t,l) in a and s.Value(a[t,l]))
        if L: st.append((t,L,'u' if s.Value(up[t]) else 'd'))
    zu=sorted({u for t,L,_ in st for l in L for u in dual[t,l] if c[u]==0})
    return st,zu
def verify(st,zu):
    used=[x for t,L,_ in st for x in (t,)+L]; assert len(used)==len(set(used))
    sat=set(zu)
    for t,L,k in st: sat|= set(L) if k=='u' else {t}
    for t,L,_ in st:
        for l in L: assert not adj(t,l) and set(dual[t,l])<=sat
def image(g,cert):
    st,zu=cert; return ([(g[t],tuple(g[l] for l in L),k) for t,L,k in st],[g[u] for u in zu])
def holds(cert,c):
    st,zu=cert
    return all(c[u]==0 for u in zu) and any(c[t]>0 and any(c[l]>0 for l in L) for t,L,k in st) and all((sum(c[l] for l in L)<=c[t]) if k=='u' else (sum(c[l] for l in L)>=c[t]) for t,L,k in st)
if __name__=='__main__':
    X=[z3.Real(f'c{i}') for i in V]
    S=z3.SolverFor('QF_LRA')
    for x in X: S.add(x>=0)
    for x in X[1:]: S.add(X[0]>=x)
    for x,y in zip(E,E[1:]): S.add(X[x]>=X[y])
    S.add(X[0]==1)
    # G disconnected or complete <=> support in a star N[v] or in a 4-cycle
    for v in V: S.add(z3.Or([X[x]>0 for x in V if x!=v and not adj(x,v)]))
    for (x,y),d in dual.items():
        if x<y and x<min(d): S.add(z3.Or([X[z]>0 for z in V if z not in (x,y)+d]))
    def clause(cert):
        st,zu=cert; o=[X[u]>0 for u in zu]
        for t,L,k in st:
            s=z3.Sum([X[l] for l in L]); o.append(s>X[t] if k=='u' else s<X[t])
        t,L,k=st[0]
        # nonempty: some star has positive centre and leaf
        o.append(z3.And([z3.Or(X[t]<=0,z3.And([X[l]<=0 for l in L])) for t,L,k in st]))
        return z3.Or(o)
    allc=[];nc=0;t0=time.time();typ=Counter();it=0
    while True:
        r=S.check()
        if r!=z3.sat: print('RESULT',r,it,nc,time.time()-t0); break
        M=S.model(); c=[Fraction(str(M.eval(x,model_completion=True))) for x in X]
        D=1
        for q in c: D=D*q.denominator//__import__('math').gcd(D,q.denominator)
        c=[int(q*D) for q in c]; it+=1
        hit=[I for ct in allc for I in ct if holds(I,c)]
        if not hit:
            ct=find(c)
            if ct is None: print('NO STAR CERT',c,it,nc,time.time()-t0); break
            verify(*ct); nc+=1; typ[len(ct[0]),sum(len(L) for _,L,_ in ct[0]),len(ct[1])]+=1
            im={};
            for g in auts:
                I=image(g,ct); im[repr((sorted((t,tuple(sorted(L)),k) for t,L,k in I[0]),sorted(I[1])))]=I
            allc.append(list(im.values())); print(nc,ct,len(im),max(c),flush=True)
            hit=[I for I in allc[-1] if holds(I,c)]
        for I in hit[:40]: S.add(clause(I))
        if it%50==0: print('it',it,nc,time.time()-t0,typ,flush=True)
