# Independent check of the polytope definition and of the counterexamples (reviewer: meaning).
import itertools, sympy, numpy as np
from fractions import Fraction as F
from scipy.optimize import linprog
def arcs(n): return [(u,v) for u in range(n) for v in range(n) if u!=v]
def rows(n,t,strictW=False):
    """list of (kind, coeffs, b) meaning coeffs.x >= b, exactly (15a)-(15e)"""
    A=arcs(n); R=[]
    for i,a in enumerate(A):
        e=[0]*len(A); e[i]=1; R.append(('lb',e,0)); R.append(('ub',[-c for c in e],-1))
    for k in range(1,n):
        for W in itertools.combinations(range(1,n),k):
            if strictW and k==n-1: continue
            if min(W)<t: R.append(('cut',[int(u not in W and v in W) for u,v in A],1))
    for v in range(n):
        ind=[int(b==v) for a,b in A]
        if v==0: R.append(('root',[-c for c in ind],0))
        else: R.append(('in',[-c for c in ind],-1))
        if v>=t: R.append(('st',[int(a==v)-2*int(b==v) for a,b in A],0))
    return A,R
def test(n,t,S,strictW=False):
    A,R=rows(n,t,strictW); assert len(S)==len(set(S)) and set(S)<=set(A)
    x=[F(int(a in S),2) for a in A]
    dot=lambda c:sum(p*q for p,q in zip(c,x) if p)
    assert all(dot(c)>=b for _,c,b in R),"infeasible"
    T=[(k,c) for k,c,b in R if dot(c)==b]
    r=sympy.Matrix([c for _,c in T]).rank()
    two=[[int(a in((u,v),(v,u))) for a in A] for u,v in S if (v,u) in S]
    rb=sympy.Matrix([c for k,c in T if k in('lb','cut')]+two).rank()   # P_BCR (1a)-(1c)
    print(n,t,'strictW' if strictW else '','| P_CM tight rank',r,'of',len(A),'| P_BCR',rb,'| Steiner indeg',
          [sum(b==v for a,b in S) for v in range(t,n)],'| 2-cycle',bool(two),
          '| spanning',all(any(v in a for a in S) for v in range(n)))
def metric(n,t,S,poly):
    """is x optimal over poly for some metric cost with c>=1 ? (Farkas/dual: c in cone of tight rows)"""
    A,R=rows(n,t); x=[F(int(a in S),2) for a in A]
    dot=lambda c:sum(p*q for p,q in zip(c,x) if p)
    T=[(1,c) for k,c,b in R if dot(c)==b and (poly=='CM' or k in('lb','cut'))]
    if poly=='BCR': T+=[(1,[-int(a in((u,v),(v,u))) for a in A]) for u,v in S if (v,u) in S]
    E={e:i for i,e in enumerate(itertools.combinations(range(n),2))}; ed=lambda u,v:E[min(u,v),max(u,v)]
    N=len(E)+len(T); Aeq=np.zeros((len(A),N))
    for i,(u,v) in enumerate(A):
        Aeq[i,ed(u,v)]=1
        for j,(_,c) in enumerate(T): Aeq[i,len(E)+j]=-c[i]
    ub=[]
    for i,j,k in itertools.permutations(range(n),3):
        if i<j: r=np.zeros(N); r[ed(i,j)]=1; r[ed(i,k)]-=1; r[ed(k,j)]-=1; ub.append(r)
    s=linprog(np.r_[np.ones(len(E)),np.zeros(len(T))],A_ub=np.array(ub),b_ub=np.zeros(len(ub)),A_eq=Aeq,b_eq=np.zeros(len(A)),bounds=[(1,None)]*len(E)+[(0,None)]*len(T))
    out=f'metric-optimal over P_{poly}: {s.message[:60]}'
    if s.status==0:
        q=[F(float(v)).limit_denominator(24) for v in s.x]
        ok=all(v>=0 for v in q) and all(v>=1 for v in q[:len(E)]) and all(q[ed(i,j)]<=q[ed(i,k)]+q[ed(k,j)] for i,j,k in itertools.permutations(range(n),3)) and all(q[ed(*a)]==sum(q[len(E)+j]*T[j][1][i] for j in range(len(T)) if q[len(E)+j]) for i,a in enumerate(A))
        out+=f' | exact rational certificate: {ok}'
    print('   ',out)
P=lambda s:[tuple(map(int,a)) for a in s.split()]
ex=[(6,5,P("01 05 14 23 35 42 51 52 53 54")),(7,5,P("01 51 02 52 03 53 04 54 05 65")),
    (10,6,P("61 71 72 82 73 93 64 84 05 95 56 97 98 09 69"))]
for e in ex:
    test(*e); metric(*e,'CM'); metric(*e,'BCR')
for e in ex: test(*e,strictW=True)
import cdd
for n,t in((4,3),(5,3),(5,4)):
    A,R=rows(n,t); keep=[i for i,a in enumerate(A) if a[1]!=0]  # arcs into root are 0
    H=[[-b]+[c[i] for i in keep] for k,c,b in R if any(c[i] for i in keep)]
    m=cdd.matrix_from_array(H,rep_type=cdd.RepType.INEQUALITY)
    V=cdd.copy_generators(cdd.polyhedron_from_matrix(m)).array  # floating point
    V={tuple(F(v).limit_denominator(60) for v in r) for r in V if r[0]==1}
    print('vertices of P_CM',(n,t),len(V),'(paper Table 1: 4, 5, 44)',flush=True)
