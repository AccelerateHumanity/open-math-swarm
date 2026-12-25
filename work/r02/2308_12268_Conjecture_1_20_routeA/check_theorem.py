# Independent checks of the steps of Theorem A (patterns with exactly one equal adjacent pair of signs).
from itertools import combinations,product
from math import comb
from collections import defaultdict
from ortools.sat.python import cp_model
def classes(n,eps,q):            # q (1-based): eps_q=eps_{q+1}=+1
    r=len(eps); cl=defaultdict(dict)
    for e in combinations(range(1,n+1),r):
        x,y=e[q-1],e[q]          # invariant: shift both runs back to parameter value 0
        key=tuple(e[i]-eps[i]*(x if i<q else y) for i in range(r))
        cl[key][(x,y)]=e
    return cl
cnt=0; shapes=set()
for r in (2,3,4,5):
  for q in range(1,r):
    eps=[0]*r; eps[q-1]=eps[q]=1
    for i in range(q-2,-1,-1): eps[i]=-eps[i+1]
    for i in range(q+1,r): eps[i]=-eps[i-1]
    for n in range(r,(13,13,13,12)[r-2]+1):
      cl=classes(n,eps,q)
      for k in (1,2,3):
        tot=0
        for A in cl.values():
          X=sorted({x for x,_ in A}); Y=sorted({y for _,y in A})
          assert X==list(range(X[0],X[-1]+1)) and Y==list(range(Y[0],Y[-1]+1))
          assert set(A)=={(x,y) for x in X for y in Y if x<y}
          shapes.add((X[-1]-X[0],Y[0]-X[0],Y[-1]-X[0]))
          tot+=sum((x+k in X and y+k in Y and x+k<y) for x in X for y in Y)
          if k<3:
            for xs in combinations(X,k+1):
              for ys in combinations(Y,k+1):
                if xs[-1]<ys[0]:       # crossing => copy of P^(m)
                  es=[A[p] for p in zip(xs,ys)]
                  for i in range(r):
                    b=[e[i] for e in es]; assert all(eps[i]*(b[j+1]-b[j])>0 for j in range(k))
                    if i<r-1: assert max(b)<min(e[i+1] for e in es)
        assert tot==comb(max(n-r*k,0),r),(n,eps,k,tot); cnt+=1
print("class decomposition and counts verified in",cnt,"cases;",len(shapes),"interval shapes")
# interval lemma: exact minimum number of missing pairs, all shapes with span <= 9
bad=num=0
for (b,c,d) in sorted(s for s in shapes if s[2]<=9):
  for k in (1,2):
    X=range(0,b+1);Y=range(c,d+1);P=[(x,y) for x in X for y in Y if x<y]
    T=sum((x+k in X and y+k in Y and x+k<y) for x in X for y in Y)
    if not T: continue
    M=cp_model.CpModel();v={p:M.NewBoolVar('') for p in P}
    for xs in combinations(X,k+1):
      for ys in combinations(Y,k+1):
        if xs[-1]<ys[0]: M.AddBoolOr([v[p] for p in zip(xs,ys)])
    M.Minimize(sum(v.values()));s=cp_model.CpSolver();s.parameters.num_workers=2;s.parameters.max_time_in_seconds=60;st=s.Solve(M)
    num+=1
    if st!=cp_model.OPTIMAL or s.ObjectiveValue()!=T: bad+=1;print("!",b,c,d,k,T,s.ObjectiveValue(),s.StatusName(st))
print("interval lemma: solved",num,"instances, disagreements",bad)
# n = rm+1
for r in (2,3,4):
  for m in (2,3,4):
    if r*m>12: continue
    for w in product((0,1),repeat=r-1):
      w=(0,)+w;n=r*m+1;M=cp_model.CpModel();v={}
      for S in combinations(range(n),r*m):
        M.AddBoolOr([v.setdefault(e,M.NewBoolVar('')) for e in (tuple(S[i*m+(j if w[i]==0 else m-1-j)] for i in range(r)) for j in range(m))])
      M.Minimize(sum(v.values()));s=cp_model.CpSolver();s.Solve(M);assert s.ObjectiveValue()==r+1
print("n=rm+1 checked")
