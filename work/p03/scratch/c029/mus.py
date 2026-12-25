# MUS (deletion-based) of the instance S(3;s,t,u): how many integers does an unsatisfiability proof need?
import sys,time,random
from pysat.solvers import Cadical153,Glucose4
def solutions(A,m,N,lim=40):
    A=sorted(A);mask=(1<<(N+1))-1;L=[1]
    for j in range(m-1):
        b=0
        for a in A:b|=L[-1]<<a
        L.append(b&mask)
    out=[]
    for x in A:
        if L[m-1]>>x&1:
            r=x;sup={x}
            for j in range(m-1,0,-1):
                c=[a for a in A if a<=r and L[j-1]>>(r-a)&1];q=[a for a in c if a in sup]
                a=(q or c)[0];sup.add(a);r-=a
            out.append(sup)
            if len(out)>=lim:break
    return out
def unsat(X,k,N,pool,S):
    # is every 3-colouring of the set X bad? pool: learnt clauses (color,support)
    v=lambda n,c:3*(n-1)+c+1
    sel=lambda n:3*N+n
    while True:
        if not S.solve(assumptions=[sel(n) for n in X]): return True, {n for n in X if sel(n) in set(S.get_core() or [])}
        M=set(S.get_model());new=False
        for c in range(3):
            A=[n for n in X if v(n,c) in M]
            if A:
                for sup in solutions(A,k[c],N): S.add_clause([-v(n,c) for n in sup]);new=True
        if not new:return False,None
def mus(s,t,u,seed=0,order=None):
    N=s*t*u-t*u-u-1;k=(s,t,u);S=Glucose4();v=lambda n,c:3*(n-1)+c+1
    for n in range(1,N+1):S.add_clause([-(3*N+n)]+[v(n,c) for c in range(3)])
    ok,X=unsat(range(1,N+1),k,N,None,S)
    if not ok:return N,None
    X=set(X);o=sorted(X);random.Random(seed).shuffle(o)
    for n in o:
        if n in X:
            ok,C=unsat(sorted(X-{n}),k,N,None,S)
            if ok:X=C
    return N,sorted(X)
if __name__=="__main__":
    t0=time.time()
    for tr in [(4,4,4),(4,4,5),(4,5,6),(5,5,5),(5,6,7),(6,6,6),(4,4,10),(6,7,8),(7,8,9),(8,8,8),(5,5,12),(6,9,13),(9,10,11),(7,7,20),(10,12,14)]:
        best=min((mus(*tr,seed=q) for q in range(3)),key=lambda z:len(z[1] or []))
        print(tr,"N",best[0],"size",best[1] and len(best[1]),best[1],round(time.time()-t0,1),flush=True)
        if time.time()-t0>float(sys.argv[1]):break
