import math
from fractions import Fraction as Fr
from plan import H,sv
C=1.125; M0=1080
flat2=[22,26,34,46,154,156,170,172,188,268,146,238]
import json; J=json.load(open("flats.json"))
fl={} # name->(m,ratio2 c)
val={}
def add(m,v,how):
    if m not in val or v<val[m][0]-1e-12: val[m]=(v,how)
for k,v,h in ((1,1,'s'),(2,1,'s'),(3,1.8,'s'),(5,7/3,'s'),(7,2.6,'s'),(9,3,'s'),(6,2.4,'s'),(10,3,'s'),(11,52/15,'s'),(13,3.4,'s'),(15,53/13,'s'),(17,4.2,'s')): add(k,v,h)
for m in H:
    if m>=4: add(m,m**.5,'H'); 
    if m>=8 and m-1<1080: add(m-1,1+(m-2)/m**.5,'core')
for p in range(5,1080):
    if sv[p] and p%4==1: add(p+1,(p+1)/p**.5,'conf')
for n in flat2:
    r=J["T%d"%n][0]
    for t in (1,2): add(n*t,r*(n*t)**.5,'T%d'%n)
for n in (19,23,25,27,29,31,33,35,37,41,45,49,51,53): add(n,J["C%d"%n][0]*n**.5,'C')
add(21,1.12179*21**.5,'D')
plan={};d={}
for n in range(1,M0):
    if n in val: d[n]=val[n][0]; plan[n]=(val[n][1],)
    else: d[n]=9e9
    # prefer H-step
    step=[m for m in H if 4<=m<n and 20736*(n-m)<=289*m]
    if step: plan[n]=('step',max(step)); d[n]=min(d[n],C*n**.5); continue
    if d[n]<=C*n**.5: continue
    best=9e9
    for m in range(max(1,int(n*.6)),n):
        if m in val and val[m][0]+d[n-m]<best: best=val[m][0]+d[n-m]; plan[n]=('comb',m,val[m][1],n-m)
    d[n]=min(d[n],best)
    if d[n]>C*n**.5: print("BAD",n,d[n]/n**.5,plan[n])
if __name__=="__main__":
    from collections import Counter
    print(Counter(p[0]+(p[2] if p[0]=='comb' else '') for p in plan.values()))
    print({n:p for n,p in plan.items() if p[0]=='comb'})
