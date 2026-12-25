# CEGAR over real weights. Certificate = bipartite set F of non-adjacent (in C) pairs, no pair with its dual,
# S = union of duals; condition (Hall): c(X) <= c(N_F(X)) for X subset of S inside one side of one component.
from star import *
import math
def find(c,tl=60):
    m=cp_model.CpModel(); W=[x for x in V if c[x]>0]
    T=[(x,y) for x in W for y in W if x<y and not adj(x,y)]
    mv={p:m.NewIntVar(0,min(c[p[0]],c[p[1]]),'') for p in T}; u={p:m.NewBoolVar('') for p in T}
    sat={x:m.NewBoolVar('') for x in W}; side={x:m.NewBoolVar('') for x in W}
    for p in T:
        m.Add(mv[p]==0).OnlyEnforceIf(u[p].Not())
        m.Add(side[p[0]]+side[p[1]]==1).OnlyEnforceIf(u[p])
        for z in dual[p]:
            if z in sat: m.AddImplication(u[p],sat[z])
        q=tuple(sorted(dual[p]))
        if p<q and q in u: m.AddBoolOr([u[p].Not(),u[q].Not()])
    for x in W:
        s=sum(mv[p] for p in T if x in p)
        m.Add(s<=c[x]); m.Add(s>=c[x]).OnlyEnforceIf(sat[x])
    m.AddBoolOr(list(u.values()))
    m.Minimize(10*sum(u.values())+sum(sat.values()))
    s=cp_model.CpSolver(); s.parameters.num_workers=1; s.parameters.max_time_in_seconds=tl
    r=s.Solve(m)
    if r==cp_model.INFEASIBLE: return None
    if r not in(cp_model.OPTIMAL,cp_model.FEASIBLE): return 'timeout'
    F=[p for p in T if s.Value(u[p])]
    return conds(F,[x for x in V if c[x]==0])
def conds(F,Z):
    """returns (F, zero vertices used, list of (X,N(X)))"""
    need={z for p in F for z in dual[p]}
    nb={x:set() for x in V}
    for x,y in F: nb[x].add(y); nb[y].add(x)
    Fs={frozenset(p) for p in F}
    assert not any(frozenset(dual[p]) in Fs for p in F)
    zu=sorted(z for z in need if not nb[z])
    S=need-set(zu); assert set(zu)<=set(Z)
    # 2-colour
    col={}; H=[]
    for r in V:
        if nb[r] and r not in col:
            col[r]=0; st=[r]; comp=[r]
            while st:
                x=st.pop()
                for y in nb[x]:
                    if y not in col: col[y]=1-col[x]; st.append(y); comp.append(y)
                    else: assert col[y]!=col[x]
            for k in (0,1):
                A=[x for x in comp if col[x]==k and x in S]
                for r2 in range(1,len(A)+1):
                    for X in itertools.combinations(A,r2):
                        N=set().union(*(nb[x] for x in X))
                        H.append((X,tuple(sorted(N))))
    # drop conditions implied by splitting into parts with disjoint neighbourhoods
    keep=[]
    for X,N in H:
        red=False
        for r in range(1,len(X)):
            for Y in itertools.combinations(X,r):
                Y2=[x for x in X if x not in Y]
                if not (set().union(*(nb[x] for x in Y)) & set().union(*(nb[x] for x in Y2))): red=True;break
            if red:break
        if not red: keep.append((X,N))
    return [tuple(sorted(p)) for p in F],zu,keep
def image(g,ct):
    F,zu,H=ct
    f=lambda t:tuple(sorted(g[x] for x in t))
    return (tuple(sorted(f(p) for p in F)),f(zu),tuple(sorted((f(X),f(N)) for X,N in H)))
def holds(ct,c):
    F,zu,H=ct
    return all(c[u]==0 for u in zu) and any(c[a]>0 and c[b]>0 for a,b in F) and all(sum(c[x] for x in X)<=sum(c[x] for x in N) for X,N in H)
if __name__=='__main__':
    X=[z3.Real(f'c{i}') for i in V]
    S=z3.SolverFor('QF_LRA')
    for x in X: S.add(x>=0)
    for x in X[1:]: S.add(X[0]>=x)
    for x,y in zip(E,E[1:]): S.add(X[x]>=X[y])
    S.add(X[0]==1)
    for v in V: S.add(z3.Or([X[x]>0 for x in V if x!=v and not adj(x,v)]))
    for (x,y),d in dual.items():
        if x<y and x<min(d): S.add(z3.Or([X[z]>0 for z in V if z not in (x,y)+d]))
    def clause(ct):
        F,zu,H=ct
        return z3.Or([X[u]>0 for u in zu]+[z3.Sum([X[x] for x in A])>z3.Sum([X[x] for x in N]) for A,N in H]+[z3.And([z3.Or(X[a]<=0,X[b]<=0) for a,b in F])])
    allc=[];nc=0;t0=time.time();typ=Counter();it=0;reps=[]
    PER=int(sys.argv[1]) if len(sys.argv)>1 else 40
    while True:
        r=S.check()
        if r!=z3.sat: print('RESULT',r,it,nc,time.time()-t0); break
        M=S.model(); c=[Fraction(str(M.eval(x,model_completion=True))) for x in X]
        D=1
        for q in c: D=D*q.denominator//math.gcd(D,q.denominator)
        c=[int(q*D) for q in c]; it+=1
        hit=[I for ct in allc for I in ct if holds(I,c)]
        if not hit:
            ct=find(c)
            if ct is None or ct=='timeout': print('NO CERT',ct,c,it,nc,time.time()-t0); break
            assert holds(ct,c); nc+=1; typ[len(ct[0]),len(ct[1]),len(ct[2])]+=1
            im={image(g,ct) for g in auts}
            allc.append(list(im)); reps.append(ct); print(nc,ct,len(im),max(c),flush=True)
            hit=[I for I in allc[-1] if holds(I,c)]
        for I in hit[:PER]: S.add(clause(I))
        if it%50==0: print('it',it,nc,time.time()-t0,typ,flush=True)
    import json; json.dump(reps,open('reps.json','w'))
