import sys,time,itertools as I
from pysat.solvers import Cadical153
from pysat.card import CardEnc
def p(*a): print(*a,flush=True)
T0=time.time()
# --- A: Schur S(3;s,t,u)
def schur(s,t,u):
    N=s*t*u-t*u-u-1; k=(s,t,u)
    S=Cadical153(); v=lambda n,c:3*(n-1)+c+1
    for n in range(1,N+1): S.add_clause([v(n,c) for c in range(3)])
    def findsol(A,m):  # solution of sum of m-1 elements = element of A ; returns support
        # min number and all counts: dp[j][x] exact j terms (bitsets)
        A=sorted(A); L=[1]; 
        mask=(1<<(N+1))-1
        for j in range(m-1):
            b=0
            for a in A: b|=L[-1]<<a
            L.append(b&mask)
        out=[]
        for x in A:
            if L[m-1]>>x&1:
                r=x;sup={x}
                for j in range(m-1,0,-1):
                    c=[a for a in A if a<=r and L[j-1]>>(r-a)&1]
                    q=[a for a in c if a in sup]
                    a=(q or c)[0]; sup.add(a); r-=a
                out.append(sup)
                if len(out)>=25: break
        return out
    it=0
    while True:
        it+=1
        if not S.solve(): return N,"UNSAT(ok)",it
        M=set(x for x in S.get_model() if x>0)
        new=False
        for c in range(3):
            A=[n for n in range(1,N+1) if v(n,c) in M]
            if A:
                for sup in findsol(A,k[c]): S.add_clause([-v(n,c) for n in sup]); new=True
        if not new: return N,"COUNTEREXAMPLE",M
        if time.time()-T0>lim: return N,"timeout",it
# --- B: Ramsey path
def ramsey(r,t,k,n):
    d=n-(-(-(k*(-(-n//(r-1))))//(k+1)))
    V=range(n);S=Cadical153();R={};B={};c=0
    for e in I.combinations(V,2):
        R[e]=c+1;B[e]=c+2;c+=2; S.add_clause([-R[e],-B[e]])
    f=lambda a,b:(min(a,b),max(a,b))
    for K in I.combinations(V,r): S.add_clause([-R[e] for e in I.combinations(K,2)])
    for P in I.permutations(V,t):
        if P[0]<P[-1]: S.add_clause([-B[f(P[i],P[i+1])] for i in range(t-1)])
    top=c
    for a in V:
        L=[X[f(a,b)] for b in V if b!=a for X in (R,B)]
        E=CardEnc.atleast(L,d,top_id=top,encoding=1); top=max(top,E.nv)
        for cl in E.clauses:S.add_clause(cl)
    from threading import Timer
    tm=Timer(tl,lambda:S.interrupt())
    S2=S
    r_=S.solve()
    if r_:
        M=set(x for x in S.get_model() if x>0)
        return d,"COUNTEREXAMPLE",[e for e in R if R[e] in M],[e for e in B if B[e] in M]
    return d,"ok"
# --- C: Ore rainbow
def ore(n):
    V=range(n);E=list(I.combinations(V,2));S=Cadical153()
    x={(i,e):i*len(E)+j+1 for i in range(n) for j,e in enumerate(E)};top=n*len(E)
    f=lambda a,b:(min(a,b),max(a,b))
    for i in range(n):
        for (u,w) in E:
            L=[x[i,f(u,z)] for z in V if z not in(u,w)]+[x[i,f(w,z)] for z in V if z not in(u,w)]
            C=CardEnc.atleast(L,n,top_id=top,encoding=1);top=max(top,C.nv)
            for cl in C.clauses:S.add_clause(cl+[x[i,(u,w)]])
    cyc=[[f(c[i],c[(i+1)%n]) for i in range(n)] for q in I.permutations(range(1,n)) if q[0]<q[-1] for c in [(0,)+q]]
    if n<=6:
        for c in cyc:
            for ph in I.permutations(range(n)): S.add_clause([-x[ph[j],c[j]] for j in range(n)])
        ok=S.solve(); 
        return ("COUNTEREXAMPLE",[[e for e in E if S.get_model()[x[i,e]-1]>0] for i in range(n)]) if ok else "ok"
which=sys.argv[1]; lim=float(sys.argv[2]); tl=300
if which=="schur":
    for tr in [(4,4,4),(4,4,8),(4,4,9),(4,5,8),(4,6,7),(4,7,7),(5,5,7),(4,4,12),(5,6,6),(4,6,8),(4,8,8),(5,6,7),(5,7,7)]:
        p("schur",tr,schur(*tr),time.time()-T0)
        if time.time()-T0>lim: break
if which=="ramsey":
    for r,t,k,n in [(3,5,1,n) for n in range(9,13)]+[(3,6,1,11),(3,6,2,21)][:1]+[(4,5,1,13)]+[(3,5,1,n) for n in range(13,17)]+[(4,5,1,14),(3,6,1,12),(3,6,1,13)]:
        p("ramsey",r,t,k,n,ramsey(r,t,k,n),time.time()-T0)
        if time.time()-T0>lim: break
if which=="ore":
    for n in (4,5,6): p("ore",n,ore(n),time.time()-T0)
