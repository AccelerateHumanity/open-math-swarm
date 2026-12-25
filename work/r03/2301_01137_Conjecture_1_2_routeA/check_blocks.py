"""Checks on the graph F (class graph: every big class is replaced by 2 vertices, multiplicities by 2).
1. chromatic numbers of the blocks; 2. chi(N(x) cap N(y)) >= r-2 for every edge xy of F except inside the
triangle b1b2b3; 3. the optimisation in the upper bound, exactly over rationals and numerically."""
import itertools, random
from fractions import Fraction as Q
from pysat.solvers import Cadical153
N=7
def blocks():
    B={}
    def mk(name):
        B[name]=(set(),set()); V,E=B[name]
        def cl(c,s=2):
            vs=[(c,i) for i in range(s)]; V.update(vs); return vs
        def join(a,b):
            for x in a:
                for y in b: E.add(frozenset((x,y)))
        return cl,join
    cl,j=mk('F1'); cl('D'); 
    for i in range(2): j(cl(('c',i),1),cl(('leaf',i),2))
    cl,j=mk('F2'); D1,D2,A0=cl('D1'),cl('D2'),cl('A0',3);u,y,z=cl('u',1),cl('y',1),cl('z',1)
    j(D1,D2);j(A0,D2);j(u,A0+D2+y+z);j(y,z);j(y+z,D1)
    cl,j=mk('F3'); U=[cl(('U',i)) for i in range(N)];W=[cl(('V',i)) for i in range(N)]
    u,v=cl('u',1),cl('v',1)
    for a in range(N):
        j(u,U[a]);j(v,W[a])
        for b in range(N):
            if a!=b: j(U[a]+W[a],U[b]+W[b])
    for a in range(N-2):
        w=cl(('w',a),1); j(w,u+v)
        for b in range(N):
            if a!=b: j(w,U[b]+W[b])
    cl,j=mk('F4'); D=[cl(('D',i)) for i in range(N+1)]
    for a,b in itertools.combinations(range(N+1),2): j(D[a],D[b])
    for a in range(N+1):
        for s in range(2):
            y,z=cl(('y',a,s),1),cl(('z',a,s),1); j(y,z)
            for b in range(N+1):
                if a!=b: j(y+z,D[b])
    cl,j=mk('F5'); bs=[cl(('b',i),1) for i in range(3)]
    for a,b in itertools.combinations(range(3),2): j(bs[a],bs[b])
    for i in range(3):
        C=[cl(('C',i,a)) for a in range(N)]
        for a in range(N): j(bs[i],C[a])
        for a,b in itertools.combinations(range(N),2): j(C[a],C[b])
    cl,j=mk('pad'); P=[cl(('P',i)) for i in range(4)]
    for a,b in itertools.combinations(P,2): j(a,b)
    return B
def col(V,E,k):
    V=list(V)
    if not V: return True
    if k<=0: return False
    s=Cadical153(); x={(v,c):i*k+c+1 for i,v in enumerate(V) for c in range(k)}
    for v in V: s.add_clause([x[v,c] for c in range(k)])
    for e in E:
        a,b=tuple(e)
        for c in range(k): s.add_clause([-x[a,c],-x[b,c]])
    return s.solve()
def chi(V,E):
    E=[e for e in E if e<=V]; k=0
    while not col(V,E,k): k+=1
    return k
B=blocks(); X={}; nb={}
for n,(V,E) in B.items():
    X[n]=chi(V,E); nb[n]={v:{w for e in E if v in e for w in e if w!=v} for v in V}
print('chi',X,'expected 2,3,8,9,8,4')
assert [X[n] for n in ('F1','F2','F3','F4','F5','pad')]==[2,3,8,9,8,4]
delta={n:max(X[n]-chi(nb[n][v],B[n][1]) for v in B[n][0]) for n in B}
print('max of chi(block)-chi(N(x))',delta)
ds=sorted(delta.values()); assert ds[-1]+ds[-2]<=3
bad=set()
for n,(V,E) in B.items():
    for e in E:
        a,b=tuple(e)
        if chi(nb[n][a]&nb[n][b],E)<X[n]-3: bad.add((n,frozenset((a[0],b[0]))))
print('edges with small common neighbourhood:',bad)
assert bad=={('F5',frozenset((('b',i),('b',j)))) for i,j in ((0,1),(0,2),(1,2))}
# Hamming code [7,4,3]
H=[c for c in itertools.product((0,1),repeat=7) if all(sum(c[i] for i in range(7) if (i+1)>>t&1)%2==0 for t in range(3))]
assert len(H)==16 and min(sum(a!=b for a,b in zip(c,d)) for c,d in itertools.combinations(H,2))==3
def e(x,k):
    p=[Q(1)]+[Q(0)]*k
    for t in x:
        for i in range(k,0,-1): p[i]+=t*p[i-1]
    return p[k]
for r in (130,131,200):
    Ls=(r-1)*Q(7,2)+16*(e([Q(1)]*(r-7)+[Q(1,2)]*7,r-1)-1)
    assert Ls==(r-1)*Q(29,8)-15
    # upper bound: a = sum mu_j in [0,7/2]; V <= min((7-a)/(7+6a), m(1-a/7)^7); value (r-1)(a+V)+1-m
    for m in range(0,60):
        best=max((r-1)*(a+min((7-a)/(7+6*a),m*(1-a/7)**7))+1-m for a in (Q(7*i,800) for i in range(401)))
        assert best<Ls or (m==16 and best==Ls),(r,m)
print('optimum ok')
