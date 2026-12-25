# psi_m(state): (prob first target m steps later is B) - (same, A); state = last k-1 values. Polynomials on each order type; min over simplex samples
import sympy as S, random, sys
from itertools import permutations
def st(x):
    s=sorted(x); return tuple(s.index(v)+1 for v in x)
def go(A,M):
    k=len(A);B=(A[-1],)+A[:-1]
    t=S.symbols('t1:%d'%k) # sorted values t1<..<t_{k-1}
    z=S.Symbol('z'); types=list(permutations(range(1,k)))
    ps={u:S.Integer(0) for u in types}
    pts=[]
    random.seed(1)
    for _ in range(3000): pts.append(sorted(random.choice([random.random(),random.random()**4,1-random.random()**4]) for _ in range(k-1)))
    g=[i/12 for i in range(13)]
    for p in permutations(g,k-1):
        if list(p)==sorted(p): pts.append(list(p))
    first=True
    for m in range(1,M+1):
        new={}
        for u in types:
            tot=0; ends=[S.Integer(0)]+list(t)+[S.Integer(1)]
            for gap in range(k):
                lo,hi=ends[gap],ends[gap+1]
                full=tuple(v+(v>gap) for v in u)+(gap+1,)
                if full==A: 
                    if m==1: tot-= hi-lo
                elif full==B:
                    if m==1: tot+= hi-lo
                elif m>1:
                    vals=sorted(list(range(k-1))+['z'],key=lambda c:(gap-0.5 if c=='z' else c))
                    # sorted values list incl z; drop first element of sequence (rank full[0])
                    sv=[z if c=='z' else t[c] for c in vals]; del sv[full[0]-1]
                    e=ps[st(full[1:])].subs(dict(zip(t,sv)),simultaneous=True)
                    tot+=S.integrate(S.expand(e),(z,lo,hi))
            new[u]=S.expand(tot)
        ps=new
        out=[]
        for u in types:
            f=S.lambdify(t,ps[u],'math'); out.append((min(f(*p) for p in pts),max(f(*p) for p in pts)))
        print(A,m,[("%.2e %.2e"%o) for o in out],flush=True)
go((1,2,3),7);go((1,3,2),9);go((2,3,1),8)
