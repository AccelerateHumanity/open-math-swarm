# readable unit-propagation refutations: minimise set of instances. T/S symmetric in sign handled as literals s(p)
import sys
from pysat.examples.musx import MUSX
from pysat.formula import WCNF
A,B,m=map(int,sys.argv[1:4])
v={}
for a in range(-A,A+1):
    for b in range(-B,B+1): v[a,b]=len(v)+1
nm=lambda p:"%dx%+dd"%p
add=lambda p,q:(p[0]+q[0],p[1]+q[1]); neg=lambda p:(-p[0],-p[1])
w=WCNF();lab=[]
def soft(c,l): w.append(c,weight=1);lab.append(l)
for p in v:
    if p!=(0,0) and (2*p[0],2*p[1]) in v: soft([-v[p],v[neg(p)],-v[2*p[0],2*p[1]]],"dbl "+nm(p))
    for q in v:
        P=add(p,q);D=add(p,neg(q))
        if P not in v or D not in v: continue
        soft([-v[p],-v[q],v[P],v[D]],"pair %s , %s -> %s or %s"%(nm(p),nm(q),nm(P),nm(D)))
for p in [(0,0),(1,0),(-1,0),(0,1),(0,-1),(1,1),(1,2)]: w.append([v[p]])
for p in [(-1,-1),(-1,-2)]: w.append([-v[p]])
if m: w.append([-v[0,m]])
r=MUSX(w,solver='cd19',verbosity=0)
c=r.compute()
print(len(c)); 
cl=[(w.soft[i-1],lab[i-1]) for i in c]
inv={v[p]:p for p in v}
val={}
for h in w.hard: val[abs(h[0])]=h[0]>0
ch=True;left=list(cl)
while ch:
    ch=False
    for x in list(left):
        c0,l=x
        if any(abs(t) in val and val[abs(t)]==(t>0) for t in c0): continue
        un=[t for t in c0 if abs(t) not in val]
        if len(un)<=1:
            print(l," => ", (("" if un[0]>0 else "NOT ")+nm(inv[abs(un[0])])) if un else "CONTRADICTION"); left.remove(x); ch=True
            if un: val[abs(un[0])]=un[0]>0
            else: sys.exit()
print("remaining");[print(l) for _,l in left]
