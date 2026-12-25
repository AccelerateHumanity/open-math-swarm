"""Independent check of the key facts in the proof of Conjecture 7.1 (arXiv:2609.19372).
Relation on F_p^2: (a,b)~(c,d) iff b+d=ac (loops allowed). Exact integer arithmetic throughout."""
import random, itertools
random.seed(1)

def check_graph(p):
    V=[(a,b) for a in range(p) for b in range(p)]
    N=[{j for j,(c,d) in enumerate(V) if (b+d-a*c)%p==0} for (a,b) in V]
    assert all(len(s)==p for s in N)
    assert all(len(N[i]&N[j])<=1 for i in range(len(V)) for j in range(i))
    n=len(V)
    # diameter 2 of the complement
    diam=all(any(z!=x and z!=y and z not in N[x] and z not in N[y] for z in range(n))
             for x in range(n) for y in range(x+1))
    # two disjoint H-edges can never both have length 2 in one tree metric that is <=2 and equals 2 only on H
    E=[(i,j) for i in range(n) for j in N[i] if i<j]
    bad=0
    for (a,b),(c,d) in itertools.combinations(E,2):
        if len({a,b,c,d})==4 and ((c in N[a] and d in N[b]) or (d in N[a] and c in N[b])): bad+=1
    assert bad==0
    # mixing: (E(U)-u^2/p)^2 <= p u^2, i.e. (p E-u^2)^2 <= p^3 u^2; random and greedily sparse/dense U
    worst=0
    for t in range(300):
        if t%3==0: U=set(random.sample(range(n),random.randint(1,n)))
        else:
            U=set(); size=random.randint(1,n); sgn=1 if t%3==1 else -1
            deg=[int(i in N[i]) for i in range(n)]
            while len(U)<size:
                x=min((i for i in range(n) if i not in U),key=lambda i:(sgn*deg[i],random.random()))
                U.add(x)
                for y in N[x]: deg[y]+=1
        e=sum(len(N[y]&U) for y in U); u=len(U)
        assert (p*e-u*u)**2<=p**3*u*u
        worst=max(worst,abs(p*e-u*u)/(p**1.5*u))
    print(f"p={p}: degrees, C4-freeness, disjoint-edge test ({len(E)} edges), mixing ok; "
          f"complement diameter<=2: {diam}; largest ratio in mixing {worst:.3f}",flush=True)
    return N,E,diam

def intersecting():
    """an intersecting family of pairs is a star or a triangle, so star + one edge (all families on 5 points)"""
    P=list(itertools.combinations(range(5),2)); m=0
    for mask in range(1,1<<len(P)):
        F=[P[i] for i in range(len(P)) if mask>>i&1]
        if all(set(x)&set(y) for x,y in itertools.combinations(F,2)):
            m+=1; assert any(sum(s not in e for e in F)<=1 for s in range(5))
    print("intersecting families on 5 points checked:",m)

def four_point():
    """random weighted trees: the largest two of the three sums are equal"""
    for _ in range(3000):
        n=random.randint(4,12); D=[[0]*n for _ in range(n)]
        for v in range(1,n):
            q=random.randrange(v); w=random.randint(1,9)
            for x in range(v): D[x][v]=D[v][x]=D[x][q]+w
        for a,b,c,d in itertools.combinations(range(n),4):
            s=sorted([D[a][b]+D[c][d],D[a][c]+D[b][d],D[a][d]+D[b][c]]); assert s[1]==s[2]
    print("four-point condition ok on 3000 random trees")

def rank_bound(p,N,E):
    """min number of stars/triangles covering E(H) = lower bound for r(G), G the complement on all p^2 points"""
    from ortools.sat.python import cp_model
    n=p*p; m=cp_model.CpModel(); s=[m.NewBoolVar('') for _ in range(n)]
    T=[(a,b,c) for (a,b) in E for c in N[a]&N[b] if c>b]
    t=[m.NewBoolVar('') for _ in T]
    cov={e:[] for e in E}
    for x,(a,b,c) in zip(t,T):
        for e in((a,b),(a,c),(b,c)): cov[e].append(x)
    for (a,b) in E: m.AddBoolOr([s[a],s[b]]+cov[a,b])
    m.Minimize(sum(s)+sum(t)); S=cp_model.CpSolver(); S.parameters.max_time_in_seconds=60; S.parameters.num_workers=1
    r=S.Solve(m); lb=int(S.BestObjectiveBound()+.999)
    print(f"  n={n}: r(G) >= {lb} (density >= {lb/n:.3f}); solver {S.StatusName(r)}, best cover {S.ObjectiveValue():.0f}",flush=True)

def numerics():
    """the final numerical steps for the parameters chosen in the proof"""
    from math import isqrt
    for n in list(range(36**2,20000))+[10**k+7 for k in range(5,10)]:
        r=isqrt(n); p=r+1
        while any(p%q==0 for q in range(2,isqrt(p)+1)): p+=1
        assert p<=2*r and n<=p*p<=16*n and 2*p+2<n
    print("choice of p ok")
four_point(); intersecting(); numerics()
for p in (3,5,7,11,13):
    N,E,diam=check_graph(p)
    if diam: rank_bound(p,N,E)
