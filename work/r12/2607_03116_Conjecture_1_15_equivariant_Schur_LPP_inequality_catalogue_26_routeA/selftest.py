# independent check: verify s_l(x;y)s_m(x;y)=sum c s_nu using the tableau formula at random integer points; y_i=i (all alpha=1)
import subprocess,sys,random,itertools
from fractions import Fraction
k,n=int(sys.argv[2]),int(sys.argv[3]); m=n-k
from functools import lru_cache
def ssyt(lam):
    cells=[(i,j) for i in range(k) for j in range(lam[i])]
    def rec(t,T):
        if t==len(cells): yield dict(T); return
        i,j=cells[t]
        lo=max(T.get((i,j-1),1),T.get((i-1,j),0)+1)
        for v in range(lo,k+1):
            T[(i,j)]=v; yield from rec(t+1,T); del T[(i,j)]
    return list(rec(0,{}))
parts=[p for p in itertools.product(range(m,-1,-1),repeat=k) if all(p[i]>=p[i+1] for i in range(k-1))]
tabs={p:ssyt(p) for p in parts}
def s(p,x):
    r=0
    for T in tabs[p]:
        q=1
        for (i,j),v in T.items(): q*=x[v-1]-(v+j-i)
        r+=q
    return r
c={}
for l in subprocess.run([sys.argv[1],str(k),str(n),'0'],capture_output=True,text=True).stdout.splitlines():
    if l[0]!='(':continue
    a,b,v,z=l.split(); f=lambda s:eval(s) if k>1 else (int(s[1:-1]),)
    c.setdefault((f(a),f(b)),{})[f(v)]=int(z)
# exact in quotient by ideal of nu not in box: evaluate at all torus fixed points of Gr(k,n)
bad=0;cnt=0
val={}
for I in parts:
    x=[I[i]+k-i for i in range(k)]   # x_i=y_{I_i+k-i+1-1}, 1-based index I_i+k-i
    for p in parts: val[p,I]=s(p,x)
for a in parts:
  for b in parts:
    for I in parts:
      cnt+=1
      if val[a,I]*val[b,I]!=sum(z*val[v,I] for v,z in c[a,b].items()): bad+=1
print('k',k,'n',n,'checks',cnt,'bad',bad)
