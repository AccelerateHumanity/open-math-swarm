"""Machine check, block by block, of the two lemmas used to show that F is not contained in G*.
Mode free: block a alone, no vertex in B; cost = 2*(parts with >=2 vertices or a big class)+(parts with one vertex);
minimum must be >= 2 chi_a, except 5 for block 2.  Mode B: block a uses B and at most chi_a - 1 parts, and any two used
vertices of B agree on all unused parts (those lie in the common neighbourhood); must be infeasible.
Pigeonhole: a big class has 2 vertices in one location (part, side); among many copies of a gadget two copies
have equal location patterns and avoid B.  Locations: (part j, side 0/1) for the first N parts, (part j) else;
the inner graph is only known to be a matching between the two sides.  B = code of distance 3, independent.
Infeasible for the relaxation => F is not a subgraph of G*.
Argument: N (3 or 7)."""
import sys, itertools
from ortools.sat.python import cp_model
def run(N,only,mode):
    p=2;tl=500;extra_part=0
    ch={1:2,2:3,3:N+1,4:N+2,5:N+1,6:p}[only]; r=N+ch+(1 if mode=='free' else 0)
    code=[c for c in itertools.product((0,1),repeat=N) if all(sum(c[i] for i in range(N) if (i+1)>>t&1)%2==0 for t in range({3:2,7:3}[N]))]
    loc=[(j,s) for j in range(r) for s in ((0,1) if j<N else (0,))]
    M=cp_model.CpModel()
    cls,sp,blk={},{},{}; EC=set();ES=set();EX=set(); twin=[]
    def C(b,n):
        if b==only: cls[b,n]=1
        return (b,n)
    def S(b,n):
        if b==only: sp[b,n]=1
        return (b,n)
    def J(a,b):
        if a[0]!=only: return
        if a in cls and b in cls: EC.add(frozenset((a,b)))
        elif a in sp and b in sp: ES.add(frozenset((a,b)))
        elif a in cls: EX.add((b,a))
        else: EX.add((a,b))
    C(1,'D'); P=[[S(1,(i,t)) for t in range(3)] for i in range(2)]
    for q in P: J(q[0],q[1]);J(q[0],q[2])
    twin+=list(zip(*P)) if only==1 else []
    D1,D2=C(2,1),C(2,2);u,y,z=S(2,'u'),S(2,'y'),S(2,'z');A=[S(2,('a',i)) for i in range(3)]
    J(D1,D2);J(u,D2);J(u,y);J(u,z);J(y,z);J(y,D1);J(z,D1)
    for a in A: J(a,u);J(a,D2)
    U=[C(3,('U',i)) for i in range(N)];V=[C(3,('V',i)) for i in range(N)];u,v=S(3,'u'),S(3,'v')
    for i in range(N):
        J(u,U[i]);J(v,V[i])
        for j in range(N):
            if i!=j: J(U[i],V[j])
            if i<j: J(U[i],U[j]);J(V[i],V[j])
    for i in range(N-2):
        w=S(3,('w',i));J(w,u);J(w,v)
        for j in range(N):
            if i!=j: J(w,U[j]);J(w,V[j])
    D=[C(4,i) for i in range(N+1)]
    for i,j in itertools.combinations(range(N+1),2): J(D[i],D[j])
    for i in range(N+1):
        e=[[S(4,(i,s,t)) for t in range(2)] for s in range(2)]
        twin+=list(zip(*e)) if only==4 else []
        for s in range(2):
            J(*e[s])
            for j in range(N+1):
                if i!=j: J(e[s][0],D[j]);J(e[s][1],D[j])
    b=[S(5,('b',i)) for i in range(3)]
    for i,j in itertools.combinations(range(3),2): J(b[i],b[j])
    for i in range(3):
        K=[C(5,('C',i,j)) for j in range(N)]
        for q in K: J(b[i],q)
        for q,q2 in itertools.combinations(K,2): J(q,q2)
    for i in range(p):
        C(6,i)
        for j in range(i): J((6,i),(6,j))
    allv=list(cls)+list(sp)
    for a,c in itertools.combinations(allv,2):
        if a[0]!=c[0]: J(a,c)
    x={}
    for c in cls:
        for l in loc: x[c,l]=M.NewBoolVar('')
        M.AddExactlyOne(x[c,l] for l in loc)
    tw={a for q in twin for a in q}
    for s in sp:
        for l in loc: x[s,l]=M.NewBoolVar('')
        for w in code: x[s,w]=M.NewBoolVar('')
        M.AddExactlyOne([x[s,l] for l in loc]+[x[s,w] for w in code])
        if s in tw:
            for w in code: M.Add(x[s,w]==0)
    for a,c in twin:
        for l in loc: M.Add(x[a,l]==x[c,l])
    at=lambda q,j:[x[q,l] for l in loc if l[0]==j]
    # injectivity on B
    for w in code: M.AddAtMostOne(x[s,w] for s in sp)
    for e in EC:
        a,c=tuple(e)
        for j in range(r): M.AddAtMostOne(at(a,j)+at(c,j))
    for s,c in EX:
        for j in range(r): M.AddAtMostOne(at(s,j)+at(c,j))    # inner degree would be >=2
        for w in code:
            for l in loc:
                if l[0]<N and l[1]!=w[l[0]]: M.AddImplication(x[s,w],x[c,l].Not())
    inner={}
    for e in ES:
        a,c=tuple(e)
        for w in code:
            for w2 in code: M.AddBoolOr([x[a,w].Not(),x[c,w2].Not()])
            for l in loc:
                if l[0]<N and l[1]!=w[l[0]]:
                    M.AddImplication(x[a,w],x[c,l].Not());M.AddImplication(x[c,w],x[a,l].Not())
        for l in loc:
            if l[0]>=N or mode=='x': M.AddBoolOr([x[a,l].Not(),x[c,l].Not()])
            else: M.AddBoolOr([x[a,l].Not(),x[c,l].Not()])
        q=M.NewBoolVar('');inner[e]=q
        for j in range(N):
            for t in (0,1): M.AddBoolOr([x[a,(j,t)].Not(),x[c,(j,1-t)].Not(),q])
    for s in sp: M.AddAtMostOne(inner[e] for e in ES if s in e)
    Bused=[x[s,w] for s in sp for w in code]
    if mode=='free':
        for v in Bused: M.Add(v==0)
        cost=[]
        for j in range(r):
            one,two=M.NewBoolVar(''),M.NewBoolVar('')
            occ=[v for q in sp for v in at(q,j)]
            for c in cls:
                for v in at(c,j): M.AddImplication(v,two)
            for v in occ: M.AddImplication(v,one)
            M.Add(sum(occ)<=1).OnlyEnforceIf(two.Not()) if occ else None
            M.AddImplication(two,one); cost+=[one,two]
        M.Minimize(sum(cost))
    else:
        M.Add(sum(Bused)>=1) if Bused else M.AddBoolOr([])
        us=[M.NewBoolVar('') for j in range(r)]; M.Add(sum(us)<=ch-1)
        for j in range(r):
            for q in allv:
                for v in at(q,j): M.AddImplication(v,us[j])
        on={w:M.NewBoolVar('') for w in code}
        for w in code:
            for q in sp: M.AddImplication(x[q,w],on[w])
        for w,w2 in itertools.combinations(code,2):
            for j in range(N):
                if w[j]!=w2[j]: M.AddBoolOr([on[w].Not(),on[w2].Not(),us[j]])
    so=cp_model.CpSolver();so.parameters.max_time_in_seconds=tl;so.parameters.num_workers=2
    st=so.StatusName(so.Solve(M)); val=so.ObjectiveValue() if mode=='free' and st in('OPTIMAL','FEASIBLE') else None
    ok=(st=='OPTIMAL' and val>=2*ch-(only==2)) if mode=='free' else st=='INFEASIBLE'
    print('N',N,'block',only,'chi',ch,mode,st,val,'OK' if ok else 'NOT CONFIRMED',flush=True)
if __name__=='__main__':
    for a in range(1,7):
        for md in ('free','B'): run(int(sys.argv[1]),a,md)
