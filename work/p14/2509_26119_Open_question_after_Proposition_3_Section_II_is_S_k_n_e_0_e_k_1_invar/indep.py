"""Max codes: S_k(n;e) by CP-SAT (exact when status OPTIMAL)."""
import itertools, sys
from ortools.sat.python import cp_model
def S(k,n,e,t=60):
    W=list(itertools.product(range(k+1),repeat=n)); m=cp_model.CpModel()
    v=[m.NewBoolVar('') for _ in W]
    def ok(x,y): return any(sum((a>=k-j)!=(b>=k-j) for a,b in zip(x,y))>2*e[j] for j in range(k))
    for i in range(len(W)):
        for j in range(i): 
            if not ok(W[i],W[j]): m.AddBoolOr(v[i].Not(),v[j].Not())
    m.Maximize(sum(v)); s=cp_model.CpSolver(); s.parameters.num_workers=2; s.parameters.max_time_in_seconds=t
    r=s.Solve(m); return s.StatusName(r),int(s.ObjectiveValue()),[''.join(map(str,W[i])) for i in range(len(W)) if s.Value(v[i])]
if __name__=='__main__':
    for w in range(1,7): print('S_2(%d;(1,1))'%w,*S(2,w,(1,1)),flush=True)
    for e in [(1,1,0),(1,0,1),(0,1,1)]:
        for n in (1,2,3,4): print('S_3',n,e,*S(3,n,e)[:2],flush=True)
    for k in (3,4):
      for z in range(k+1):
        for f in range(k+1-z):
          base=[0]*z+[1]*(k-z-f)+[2]*f
          vals={p:S(k,3,p,20)[:2] for p in set(itertools.permutations(base))} if k==3 else {}
          if vals: print('n=3',base,set(vals.values()),'predicted',(z+1)**3+(k-z-f),flush=True)
