"""Machine check that F does not embed in G* (relaxation, for large class sizes).
Pigeonhole: a big class has 2 vertices in one location (part, side); among many copies of a gadget two copies
have equal location patterns and avoid B.  Locations: (part j, side 0/1) for the first N parts, (part j) else;
the inner graph is only known to be a matching between the two sides.  B = code of distance 3, independent.
Infeasible for the relaxation => F is not a subgraph of G*.
Arguments: N (3 or 7), p (number of extra classes), mode."""
import sys, itertools
from ortools.sat.python import cp_model
def run(N,p,mode='good',tl=1500,extra_part=0):
    r=2+3+(N+1)+(N+2)+(N+1)+p-1+extra_part
    code=[c for c in itertools.product((0,1),repeat=N) if all(sum(c[i] for i in range(N) if (i+1)>>t&1)%2==0 for t in range({3:2,7:3}[N]))]
    loc=[(j,s) for j in range(r) for s in ((0,1) if j<N else (0,))]
    M=cp_model.CpModel()
    cls,sp,blk={},{},{}; EC=set();ES=set();EX=set(); twin=[]
    def C(b,n): cls[b,n]=1; return (b,n)
    def S(b,n): sp[b,n]=1; return (b,n)
    def J(a,b): 
        if a in cls and b in cls: EC.add(frozenset((a,b)))
        elif a in sp and b in sp: ES.add(frozenset((a,b)))
        elif a in cls: EX.add((b,a))
        else: EX.add((a,b))
    C(1,'D'); P=[[S(1,(i,t)) for t in range(3)] for i in range(2)]
    for q in P: J(q[0],q[1]);J(q[0],q[2])
    twin+=list(zip(*P))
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
        twin+=list(zip(*e))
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
    # redundant clique cuts: one class per colour of every block
    reps=[[(1,'D')],[(2,1),(2,2)],[(4,i) for i in range(N+1)],[(6,i) for i in range(p)]]
    base=[c for q in reps for c in q]
    for A3 in ('U','V'):
        for i in range(3):
            K=base+[(3,(A3,j)) for j in range(N)]+[(5,('C',i,j)) for j in range(N)]
            for j in range(r): M.AddAtMostOne(v for c in K for v in at(c,j))
    # symmetry breaking: parts >= N are interchangeable (for N=3 the first three as well), so the mutually
    # complete core classes may be assumed to be in increasing order there
    K=base+[(3,('U',j)) for j in range(N)]+[(5,('C',0,j)) for j in range(N)]
    pos={}
    for c in K:
        pos[c]=M.NewIntVar(0,r-1,''); M.Add(pos[c]==sum(l[0]*x[c,l] for l in loc))
        pos[c,'r']=M.NewBoolVar(''); M.Add(sum(x[c,l] for l in loc if l[0]<N)==pos[c,'r'])
    M.AddAllDifferent([pos[c] for c in K])
    for c,d in itertools.combinations(K,2):
        M.Add(pos[c]<pos[d]).OnlyEnforceIf([pos[c,'r'].Not(),pos[d,'r'].Not()])
        if N==3: M.Add(pos[c]<pos[d]).OnlyEnforceIf([pos[c,'r'],pos[d,'r']])
    if mode!='good': M.AddHint(pos[K[0]],0)
    so=cp_model.CpSolver();so.parameters.max_time_in_seconds=tl;so.parameters.num_workers=2
    st=so.StatusName(so.Solve(M)); print('N',N,'p',p,'r',r,st,round(so.WallTime(),1),flush=True)
    return st
if __name__=='__main__': run(int(sys.argv[1]),int(sys.argv[2]),tl=float(sys.argv[3]),extra_part=int(sys.argv[4]) if len(sys.argv)>4 else 0)
