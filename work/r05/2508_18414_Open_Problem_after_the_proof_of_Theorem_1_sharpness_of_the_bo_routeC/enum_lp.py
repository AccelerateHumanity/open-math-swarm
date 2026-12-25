"""Superset of all 'obtuse patterns' of n=4,5,6 planar points in general position without right angles.
Pattern: each triple -> vertex of its obtuse angle, or -1 (acute).  Angles are LP variables (unit: right angle):
triangle sum 2; additivity / full turn 4 at each vertex, read off from the order type (chirotope)."""
import itertools, random, sys, pickle, numpy as np, highspy
def chi(P,i,j,k):
    return ((P[j][0]-P[i][0])*(P[k][1]-P[i][1])-(P[j][1]-P[i][1])*(P[k][0]-P[i][0]))>0
def chirotope(P):
    n=len(P); return tuple(chi(P,*t) for t in itertools.combinations(range(n),3))
def sgn(c,ix,i,j,k):
    t=[i,j,k]; s=1
    for a in range(3):
        for b in range(a+1,3):
            if t[a]>t[b]: s=-s
    v=1 if c[ix[tuple(sorted(t))]] else -1
    return v*s
class M:
    def __init__(s,n,c):
        s.n=n; s.T=list(itertools.combinations(range(n),3)); ix={t:a for a,t in enumerate(s.T)}
        s.var={}
        for t in s.T:
            for v in t: s.var[v,t]=len(s.var)
        N=len(s.var); h=highspy.Highs(); h.setOptionValue('output_flag',False); h.setOptionValue('threads',1)
        inf=highspy.kHighsInf
        for _ in range(N): h.addVar(0,2)
        h.addVar(0,1); s.e=N; h.changeColCost(N,-1.0)
        for v in range(N): h.addRow(0,inf,2,np.array([v,N],dtype=np.int32),np.array([1.,-1.]))
        for v in range(N): h.addRow(-inf,2,2,np.array([v,N],dtype=np.int32),np.array([1.,1.]))
        s.lo=N   # rows N..2N-1 upper;  row index lo rows 0..N-1
        for t in s.T: h.addRow(2,2,3,np.array([s.var[v,t] for v in t],dtype=np.int32),np.ones(3))
        for i in range(n):
            for tr in itertools.combinations([x for x in range(n) if x!=i],3):
                mid=None
                for m in tr:
                    j,l=[x for x in tr if x!=m]
                    a,b,d=sgn(c,ix,i,j,m),sgn(c,ix,i,m,l),sgn(c,ix,i,j,l)
                    if a==b==d: mid=(j,m,l)
                A=lambda x,y:s.var[i,tuple(sorted((i,x,y)))]
                if mid:
                    j,m,l=mid; h.addRow(0,0,3,np.array([A(j,m),A(m,l),A(j,l)],dtype=np.int32),np.array([1.,1.,-1.]))
                else:
                    j,m,l=tr; h.addRow(4,4,3,np.array([A(j,m),A(m,l),A(j,l)],dtype=np.int32),np.ones(3))
        s.h=h;s.N=N;s.inf=inf;s.cur=[None]*len(s.T);s.cnt=0
    def set(s,a,v):  # v None: free, -1 acute, vertex
        if s.cur[a]==v: return
        s.cur[a]=v; t=s.T[a]
        for w in t:
            x=s.var[w,t]
            if v==w: s.h.changeRowBounds(x,1,s.inf); s.h.changeRowBounds(s.N+x,-s.inf,2)
            elif v==-1: s.h.changeRowBounds(x,0,s.inf); s.h.changeRowBounds(s.N+x,-s.inf,1)
            else: s.h.changeRowBounds(x,0,s.inf); s.h.changeRowBounds(s.N+x,-s.inf,2)
    def feas(s):
        s.cnt+=1; s.h.run()
        if s.h.getModelStatus()!=highspy.HighsModelStatus.kOptimal: return False
        return -s.h.getObjectiveValue()>1e-7
def patterns(n,c):
    m=M(n,c); out=[]
    def rec(a):
        if a==len(m.T): out.append(tuple(m.cur)); return
        for v in (-1,)+m.T[a]:
            m.set(a,v)
            if m.feas(): rec(a+1)
        m.set(a,None)
    rec(0); return out
def canon(n,pat,T,perms,cache):
    pass
def order_types(n,cnt,seed=1):
    rnd=random.Random(seed); reps={}
    T=list(itertools.combinations(range(n),3)); perms=list(itertools.permutations(range(n)))
    ix={t:a for a,t in enumerate(T)}; seen={}
    while len(reps)<cnt:
        k=rnd.random()
        P=[(rnd.gauss(0,1),rnd.gauss(0,1)) for _ in range(n)] if k<.5 else [((lambda r,t:(r*np.cos(t),r*np.sin(t)))(rnd.choice([.2,.5,1,1.01]),rnd.random()*6.2832)) for _ in range(n)]
        c=chirotope(P)
        if c in seen: continue
        for p in perms:
            d=tuple(sgn(c,ix,p[t[0]],p[t[1]],p[t[2]])>0 for t in T); seen[d]=1; seen[tuple(not x for x in d)]=1
        reps[c]=P
    return list(reps)
