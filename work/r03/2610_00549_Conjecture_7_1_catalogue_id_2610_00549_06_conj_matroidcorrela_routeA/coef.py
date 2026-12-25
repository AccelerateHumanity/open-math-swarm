import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from indep import chk
for p in range(1,5):
  for q in range(p,7-p if p<3 else 5):
    n=p+q; v=[]
    for i in range(n): v+=[1<<i,1<<i|1<<n]
    G,B,_=chk(v,(1<<p)-1,((1<<q)-1)<<p); print(p,q,"good",len(G),"bad",len(B))
