# Two-tour splice criterion for X in {0,1}^k, |X|>=3. Interval-free check with 50-digit decimals; prints worst margin.
import sys; sys.argv=['x']
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()): from thr import A,tab
from decimal import Decimal as Dc,getcontext; getcontext().prec=50
for name,B in(("elementary",A),("table",tab)):
  bad=[]
  for k in range(4,61):
    p=[(Dc(j)**k).sqrt() for j in range(k+1)]; K=p[k]; worst=Dc(-9)
    for j0 in range(1,k+1):
      R=Dc(0)
      for L in range(0,j0+1):        # L=largest non-final edge (0: impossible since |X|>=3, kept harmless)
        if L==0: continue
        if B(k,L)<3: break
        R+=(B(k,L)-2)*(p[L]-p[L-1])
        jj=min(j0,k-1)               # |X|>=3 => greedy last edge <= k-1
        a=R+p[jj]+K
        b=R-p[L]+p[min(k,2*k-2*jj)]+p[k-L]+K
        w=(min(a,b)-2*K)/K
        if w>worst: worst=w;arg=(j0,L)
    if k<18: print(name,k,"worst (bound-2k^(k/2))/k^(k/2) = %.4f at"%worst,arg)
    if worst>0: bad.append(k)
  print(name,"fails for k in",bad)
