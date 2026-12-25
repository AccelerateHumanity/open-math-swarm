# m gaps, 2m endpoints; exchange inequalities for the minimal tour; look for weights w>=0 on the 2^(2m-1) column
# types with H4- and H6-free support, such that the tour is optimal under all re-orderings of the m segments and
# the m rows of L at the gaps contain a square submatrix M of order m that is almost TU.
import sys, itertools, numpy as np
from ortools.linear_solver import pywraplp
m=int(sys.argv[1]); maxmove=int(sys.argv[2]) if len(sys.argv)>2 else m
n=2*m
# endpoints: segment i has ends s_i=2i (start), e_i=2i+1 (end); gaps: e_i -> s_{i+1}, last: e_{m-1} -> -s_0
types=[(1,)+t for t in itertools.product((1,-1),repeat=n-1)]
gaps=[(2*i+1,(2*i+2)%n,1 if i<m-1 else -1) for i in range(m)]
def Lcol(t): return tuple((t[a]-e*t[b])//2 for a,b,e in gaps)
def cost(edges,t): return sum(1 for a,b,e in edges if t[a]!=e*t[b])
moves=set()
for perm in itertools.permutations(range(1,m)):
  for fl in itertools.product((0,1),repeat=m-1):
    for sg in itertools.product((1,-1),repeat=m-1):
      cur=(1,1);ed=[]
      for p,f,s in zip(perm,fl,sg):
        st,en=(2*p,2*p+1) if not f else (2*p+1,2*p)
        ed.append((cur[0],st,cur[1]*s)); cur=(en,s)
      ed.append((cur[0],0,-cur[1]))
      key=frozenset((min(a,b),max(a,b),e) for a,b,e in ed)
      moves.add(key)
g0=frozenset((min(a,b),max(a,b),e) for a,b,e in gaps)
moves.discard(g0); moves=[M for M in moves if len(g0-M)<=maxmove]
print(m,"moves",len(moves),"types",len(types),flush=True)
def hsets(h,rows):
  pass
H4=np.array([[1,1,1,1],[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]])
H6=np.array([[1,1,1,1,1,1],[1,-1,-1,1,1,1],[1,1,-1,-1,1,1],[1,1,1,-1,-1,1],[1,1,1,1,-1,-1],[1,-1,1,1,1,-1]])
def norm(v): return tuple(x*v[0] for x in v)
def orbit(H):
  k=len(H);S=set()
  start=frozenset(norm(tuple(H[:,j])) for j in range(k));S.add(start);st=[start]
  while st:
    X=st.pop()
    for g in range(k):
      Y=frozenset(norm(tuple(-c[i] if i==g else c[i] for i in range(k))) for c in X)
      if Y not in S:S.add(Y);st.append(Y)
      if g<k-1:
        def sw(c):
          c=list(c);c[g],c[g+1]=c[g+1],c[g];return norm(tuple(c))
        Y=frozenset(map(sw,X))
        if Y not in S:S.add(Y);st.append(Y)
  return S
O4=orbit(H4);O6=orbit(H6) if n>=6 else []
print("H4 sets",len(O4),"H6 sets",len(O6),flush=True)
# classes of almost TU M: choose column types a_1..a_m by their L-parts; symmetric choice reduction by enumeration
cols=sorted(set(Lcol(t) for t in types))
def det(M): return round(np.linalg.det(np.array(M,float)))
def almost(M):
  if abs(det(M))!=2: return False
  A=np.array(M)
  for k in range(2,m):
    for r in itertools.combinations(range(m),k):
      for c in itertools.combinations(range(m),k):
        if abs(det(A[np.ix_(r,c)]))>1:return False
  return True
norm0=lambda v: v if next((x for x in v if x),1)>0 else tuple(-x for x in v)
pc=sorted(set(norm0(c) for c in cols if any(c)))
Ms=[M for M in itertools.combinations(pc,m) if almost(M)]
print("almost TU column sets",len(Ms),flush=True)
res=0
def solve(M):
  s=pywraplp.Solver.CreateSolver("SCIP"); 
  w=[s.NumVar(0,1,"") for _ in types]; y=[s.BoolVar("") for _ in types]
  for i in range(len(types)): s.Add(w[i]<=y[i])
  for mv in moves:
    d=[(cost(mv,t)-cost(gaps,t)) for t in types]
    s.Add(sum(d[i]*w[i] for i in range(len(types)) if d[i])>=0)
  for k,O in ((4,O4),(6,O6)):
    for Q in itertools.combinations(range(n),k):
      pres={}
      for i,t in enumerate(types): pres.setdefault(norm(tuple(t[q] for q in Q)),[]).append(i)
      z={}
      for key,l in pres.items():
        if len(l)==1: z[key]=y[l[0]]
        else:
          z[key]=s.NumVar(0,1,"")
          for i in l: s.Add(z[key]>=y[i])
      for X in O: s.Add(sum(z[c] for c in X)<=k-1)
  for c in M: s.Add(sum(w[i] for i,t in enumerate(types) if norm0(Lcol(t))==c)>=0.01)
  s.SetTimeLimit(600000)
  r=s.Solve()
  return r,[(types[i],w[i].solution_value()) for i in range(len(types)) if r==0 and w[i].solution_value()>1e-6]
for M in Ms:
  r,sol=solve(M);print(M,{0:"FEASIBLE",2:"infeasible"}.get(r,r),sol if r==0 else "",flush=True)
