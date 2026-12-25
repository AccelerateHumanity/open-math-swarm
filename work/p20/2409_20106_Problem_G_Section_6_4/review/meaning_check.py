# Independent check of the MEANING of the Lean definitions.
# (1) Lean definition transcribed literally: all (p-1)-minors of 1-Burau(word), each normalised up to +-t^k.
# (2) Alexander polynomial from a different source: the Wirtinger presentation read off the
#     closed braid diagram (crossing/arc colouring matrix), one row and one column deleted.
# Compares both up to +-t^k and tests the trapezoidal condition.
from sympy import symbols, Matrix, Poly, eye, cancel, together, fraction
from sympy.polys.matrices import DomainMatrix
from sympy import ZZ, QQ
t=symbols('t')
def gen(p,i,pos):
    M=[[0]*p for _ in range(p)]
    for a in range(p):
        for b in range(p):
            if a==i and b==i: v=(1-t) if pos else 0
            elif a==i and b==i+1: v=t if pos else 1
            elif a==i+1 and b==i: v=1 if pos else 1/t
            elif a==i+1 and b==i+1: v=0 if pos else 1-1/t
            else: v=1 if a==b else 0
            M[a][b]=v
    return Matrix(M)
def word(p,q): return [(i,i%2==0) for i in range(p-1)]*q
def norm(f):
    f=fraction(together(f))[0]; P=Poly(f,t)
    c=P.all_coeffs()[::-1]
    while c and c[0]==0: c=c[1:]
    if c and c[0]<0: c=[-x for x in c]
    return [int(x) for x in c]
def lean(p,q):
    B=eye(p)
    for (i,s) in word(p,q): B=(B*gen(p,i,s)).applyfunc(lambda x: cancel(x))
    # clear denominators per matrix by a power of t (a unit)
    A=eye(p)-B
    k=0
    for x in A:
        k=max(k,Poly(fraction(cancel(x))[1],t).degree())
    A=(A*t**k).applyfunc(cancel)
    D=DomainMatrix([[ZZ[t].from_sympy(x.expand()) for x in A.row(r)] for r in range(p)],(p,p),ZZ[t])
    out=set()
    for r in range(p):
        for c in range(p):
            m=D.to_Matrix(); m.row_del(r); m.col_del(c)
            out.add(tuple(norm(DomainMatrix([[ZZ[t].from_sympy(m[i,j]) for j in range(p-1)] for i in range(p-1)],(p-1,p-1),ZZ[t]).convert_to(QQ.frac_field(t)).det().as_expr())))
    return out
def wirtinger(p,q):
    # arcs: current label per strand position; a crossing: over arc x keeps label, under arc y -> new z
    arcs=list(range(p)); n=p; rel=[]
    for (i,s) in word(p,q):
        a,b=arcs[i],arcs[i+1]
        if s: over,under=a,b     # left strand passes over
        else: over,under=b,a
        new=n; n+=1
        # x_new = over^e under over^-e -> new = (1-t^e) over + t^e under
        rel.append((new,over,under,1 if s else -1))
        if s: arcs[i],arcs[i+1]=new,over
        else: arcs[i],arcs[i+1]=over,new
    par=list(range(n))
    def f(x):
        while par[x]!=x: x=par[x]
        return x
    for j in range(p): par[f(arcs[j])]=f(j)
    ids={r:k for k,r in enumerate(sorted({f(x) for x in range(n)}))}
    N=len(rel); assert N==len(ids),(N,len(ids))
    M=[[0]*N for _ in range(N)]
    for r,(z,o,u,e) in enumerate(rel):
        # multiply by t when e=-1
        cz,co,cu=(-1,1-t,t) if e==1 else (-t,t-1,1)
        for x,c in ((z,cz),(o,co),(u,cu)): M[r][ids[f(x)]]+=c
    m=DomainMatrix([[ZZ[t].from_sympy((M[r][c]+0*t).expand() if hasattr(M[r][c],'expand') else __import__('sympy').Integer(M[r][c])) for c in range(N-1)] for r in range(N-1)],(N-1,N-1),ZZ[t])
    d=m.convert_to(QQ.frac_field(t)).det()
    return norm(d.as_expr() if hasattr(d,'as_expr') else d)
for p,q in [(3,2),(3,4),(3,5),(4,3),(4,5),(5,2),(5,3),(5,4),(7,2),(7,3),(6,5)]:
    L=lean(p,q); W=wirtinger(p,q)
    one=len(L)==1; c=list(next(iter(L)))
    a=[x*(-1)**i for i,x in enumerate(c)]; n=(len(a)-1)//2
    ok=len(a)%2==1 and all(x>0 for x in a) and all(a[i]<a[i+1] for i in range(n)) and a==a[::-1]
    print(p,q,"all minors associate:",one,"equals Wirtinger:",c==W,"trapezoid r=0:",ok,"deg",len(a)-1,(p-1)*(q-1),"sum",sum(c),"first half",a[:n+1],flush=True)
