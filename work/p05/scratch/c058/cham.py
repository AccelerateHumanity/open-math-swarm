import itertools, random, sys
import numpy as np
from scipy.optimize import linprog
from math import comb
from ortools.sat.python import cp_model
def chambers(A,b):
    n,d=A.shape; ch=[]
    for s in itertools.product([1,-1],repeat=n):
        s=np.array(s)
        # s_i(a_i x - b_i) >= 1  -> -s_i a_i x <= -1 - s_i b_i
        Aub=np.hstack([-(s[:,None]*A),np.ones((n,1))])
        res=linprog(np.r_[np.zeros(d),-1],A_ub=Aub,b_ub=-s*b,bounds=[(None,None)]*d+[(None,1)],method='highs')
        if res.status==0 and -res.fun>1e-9: ch.append(tuple(s))
    return ch
def minbd(ch,size):
    idx={c:i for i,c in enumerate(ch)}
    E=[]
    for c in ch:
        for j in range(len(c)):
            c2=list(c);c2[j]=-c2[j];c2=tuple(c2)
            if c2 in idx and idx[c]<idx[c2]: E.append((idx[c],idx[c2]))
    m=cp_model.CpModel(); X=[m.NewBoolVar('') for _ in ch]; m.Add(sum(X)==size)
    Y=[]
    for u,v in E:
        y=m.NewBoolVar(''); m.Add(y>=X[u]-X[v]); m.Add(y>=X[v]-X[u]); Y.append(y)
    m.Minimize(sum(Y)); m.Add(X[0]==1) if False else None
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=60; s.parameters.num_workers=1
    st=s.Solve(m); return s.ObjectiveValue(), s.StatusName(st)
random.seed(int(sys.argv[1]))
for d in [3,4]:
  for n in range(d+2, {3:9,4:9}[d]):
    for t in range(3):
        A=np.random.randn(n,d); b=np.random.randn(n)
        ch=chambers(A,b); N=len(ch); assert N==sum(comb(n,i) for i in range(d+1)),(N,n,d)
        for k in range(d-1,n):
            s=sum(comb(k,i) for i in range(d+1))
            if 2*s>N: break
            bound=sum(comb(k,i) for i in range(d))
            v,stt=minbd(ch,s)
            print(d,n,t,k,s,'min',v,'bound',bound,stt,'FAIL' if v<bound else '',flush=True)
