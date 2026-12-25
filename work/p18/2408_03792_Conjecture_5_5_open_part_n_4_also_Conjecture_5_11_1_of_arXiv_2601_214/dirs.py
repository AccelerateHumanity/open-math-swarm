# F-polynomials of cluster monomials (all triangulations): test log-concavity of y-coefficients along every small direction u.
import itertools,sys,random
from collections import defaultdict
def setup(n,T):
    N=n+3; E={e:i for i,e in enumerate(T)}
    isE=lambda a,b:(abs(a-b) in(1,N-1)) or (min(a,b),max(a,b)) in E
    tris=[t for t in itertools.combinations(range(N),3) if isE(t[0],t[1]) and isE(t[1],t[2]) and isE(t[0],t[2])]
    arrows=[]
    for (a,b,c) in tris:
        s=[(a,b),(b,c),(a,c)]
        for i in range(3):
            p,q=s[i],s[(i+1)%3]
            if p in E and q in E: arrows.append((E[p],E[q]))   # p => q
    return N,E,arrows
def cr(e,f): 
    a,b=e;c,d=f
    return len({a,b,c,d})==4 and ((a<c<b)!=(a<d<b))
def ideals(e,E,arrows):
    S=[i for f,i in E.items() if cr(e,f)]; Ar=[(p,q) for p,q in arrows if p in S and q in S]
    out=[]
    # arrows between crossed diagonals: strand passes them consecutively iff they share a triangle (true for polygon)
    for r in range(len(S)+1):
        for I in itertools.combinations(S,r):
            I=set(I)
            if all(q in I or p not in I for p,q in Ar): out.append(tuple(1 if i in I else 0 for i in range(len(E))))
    return out
def tris_all(i,j):
    if j-i<2: yield (); return
    for k in range(i+1,j):
        e=((i,k),) if k-i>1 else (); f=((k,j),) if j-k>1 else ()
        for a in tris_all(i,k):
            for b in tris_all(k,j): yield e+f+a+b
def canon(T,N):
    best=None
    for r in range(N):
        for s in(1,-1):
            U=tuple(sorted(tuple(sorted(((s*a+r)%N,(s*b+r)%N))) for a,b in T))
            if best is None or U<best: best=U
    return best
def mul(P,Q):
    R=defaultdict(int)
    for a,x in P.items():
        for b in Q: R[tuple(map(int.__add__,a,b))]+=x
    return R
if __name__=="__main__":
    n=int(sys.argv[1]);mx=int(sys.argv[2]);ur=int(sys.argv[3]);N=n+3
    allT=[tuple(sorted(t)) for t in tris_all(0,N-1)]
    for T in sorted({canon(t,N) for t in allT}):
        _,E,ar=setup(n,T); bad=defaultdict(list); us=[u for u in itertools.product(range(-ur,ur+1),repeat=n) if u>(0,)*n]
        for C in allT:
            C=[c for c in C if c not in E]; ids={c:ideals(c,E,ar) for c in C}
            for ex in itertools.product(range(1,mx+1),repeat=len(C)):
                P={(0,)*n:1}
                for c,e in zip(C,ex):
                    for _ in range(e): P=mul(P,ids[c])
                for u in us:
                    if len(bad[u])>0: continue
                    for k,v in P.items():
                        k1=tuple(map(int.__add__,k,u));k2=tuple(map(int.__add__,k1,u))
                        w=P.get(k2,0)
                        if w and v*w>P.get(k1,0)**2: bad[u].append((C,ex,k1,v,P.get(k1,0),w));break
        print("T",T,"arrows",ar)
        for u in us:
            if bad[u]: print("  fails u=",u,bad[u][0])
        sys.stdout.flush()
