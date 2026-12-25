# Checks of every step of writeup.md on small cases.
import itertools as I, random
from math import comb
from collections import defaultdict
from ortools.sat.python import cp_model
C=lambda n,r: comb(n,r) if n>=r and n>=0 else 0
random.seed(5)
def cross(cells,m):
    cs=set(cells); xs=sorted({x for x,_ in cs}|{y for _,y in cs})
    for v in I.combinations(xs,2*m):
        k=[(v[j],v[m+j]) for j in range(m)]
        if all(c in cs for c in k): yield k
# Lemma 1: max crossing-free subset of R(X,Y) equals |R|-U
cnt=0
for m in (1,2,3):
  k=m-1
  for N in range(2,9):
    for _ in range(12):
      l1,l2=sorted(random.choices(range(1,N+1),k=2)); r1,r2=sorted(random.choices(range(1,N+1),k=2))
      R=[(x,y) for x in range(l1,l2+1) for y in range(r1,r2+1) if x<y]
      U=sum(1 for x,y in R if x+k<=l2 and y+k<=r2 and y-x>k)
      M=cp_model.CpModel(); b={c:M.NewBoolVar(str(c)) for c in R}
      for K in cross(R,m): M.Add(sum(b[c] for c in K)<=m-1)
      M.Maximize(sum(b.values())); S=cp_model.CpSolver(); S.parameters.num_workers=1; st=S.Solve(M)
      assert st==cp_model.OPTIMAL and round(S.ObjectiveValue())==len(R)-U,(m,l1,l2,r1,r2); cnt+=1
print("Lemma 1 ok on",cnt,"regions")
def cliques(n,r,m,eps):
    for x in I.combinations(range(1,n+1),r*m):
        yield [tuple(x[i*m+(j if eps[i]>0 else m-1-j)] for i in range(r)) for j in range(m)]
def partition(eps,eq):   # greedy partition of the equal pairs into alternating subsequences
    J=[]
    for i in eq:
        for p in J:
            if eps[p[-1]]!=eps[i]: p.append(i); break
        else: J.append([i])
    return J
def test(n,r,m,eps,T):
    k=m-1; E=list(I.combinations(range(1,n+1),r)); idx={e:i for i,e in enumerate(E)}; full=comb(n,r)
    K=[[idx[e] for e in c] for c in cliques(n,r,m,eps)]; inc=[[] for _ in E]
    for a,c in enumerate(K):
        for e in c: inc[e].append(a)
    eq=[i for i in range(r-1) if eps[i]==eps[i+1]]; q=len(eq); Js=partition(eps,eq); reg=[]
    def tau(J):               # 0 = moves with x, 1 = moves with y
        t=[]; cur=0 if eps[J[0]]>0 else 1
        for j in range(r):
            t.append(cur)
            if j in J: assert cur==(0 if eps[j]>0 else 1); cur=1-cur
        return t
    taus=[tau(J) for J in Js]
    def cls(e,a):
        t=taus[a]; x0=t.index(0); y0=t.index(1)
        x=eps[x0]*e[x0]; y=eps[y0]*e[y0]
        c=tuple(e[j]-eps[j]*(y if t[j] else x) for j in range(r))
        return c,x,y
    bound=0
    for a,J in enumerate(Js):
        d=defaultdict(set); tot=0; reg.append({})
        for e in E:
            c,x,y=cls(e,a); d[c].add((y-min(e[i+1]-e[i] for i in J),y))
        for c,R in d.items():
            X={x for x,_ in R}; Y={y for _,y in R}
            U=sum(y-x>k and (x+k,y+k) in R for x,y in R)
            # the class is exactly a region {x in interval, y in interval, x<y}
            assert R=={(x,y) for x in range(min(X),max(X)+1) for y in range(min(Y),max(Y)+1) if x<y}
            reg[a][c]=len(R)-U; tot+=U
        assert tot==C(n-(r-q+len(J))*k,r)
        bound+=full-tot
    if not q: bound=full-C(n-r*k,r)
    B2=2*r*k*comb(n-1,r-1); best=0
    def wmin(e):
        w=[(2*(e[i+1]-e[i]) if eps[i]==eps[i+1] else e[i+1]-e[i],i) for i in range(r-1)]
        return min(w+[(2*e[0],-1),(2*(n+1-e[-1]),r-1)])[1]
    for t in range(T):
        o=list(range(len(E))); random.shuffle(o)
        if t%2:
            vw=[random.random() for _ in range(n+1)]; o.sort(key=lambda a:sum(vw[v] for v in E[a]))
        c=[0]*len(K); G=[]
        for e in o:
            if all(c[a]<k for a in inc[e]):
                G.append(E[e])
                for a in inc[e]: c[a]+=1
        best=max(best,len(G)); assert len(G)<=min(bound,B2)
        if q:
            d=defaultdict(int)
            for e in G:
                i=min(eq,key=lambda i:e[i+1]-e[i]); a=[i in J for J in Js].index(True); d[a,cls(e,a)[0]]+=1
            for (a,c0),v in d.items(): assert v<=reg[a][c0]
        d=defaultdict(int)
        for e in G: d[wmin(e)]+=1
        for i,v in d.items(): assert v<=(1 if i in(-1,r-1) else 2)*k*comb(n-1,r-1)
    print("n%d r%d m%d %s p=%d best %d conjecture %d Thm2 %d Thm3 %d"%(n,r,m,''.join('+' if e>0 else '-' for e in eps),len(Js),best,full-C(n-r*k,r),bound,B2),flush=True)
for n,r,m in [(7,3,2),(9,3,2),(10,3,3),(11,3,3),(9,4,2),(10,4,2),(13,4,3),(11,5,2)]:
    for t in I.product((1,-1),repeat=r-1):
        if n==13 and t!=(1,-1,-1): continue
        test(n,r,m,(1,)+t,30 if r==3 else 8)
