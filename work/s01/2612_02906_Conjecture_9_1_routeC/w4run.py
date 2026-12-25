"""Which (K,chi) to test, with expected dim (S(x)S)^{K,chi}=sum_lam g(lam) mult; every lam|-10 must be covered."""
import pickle,subprocess
from math import factorial,prod
from collections import defaultdict
G={l:v[0] for l,v in pickle.load(open("/root/lab/tmp/saxlC_4.pkl","rb")).items()}
def conj(l): return tuple(sum(1 for x in l if x>i) for i in range(l[0])) if l else ()
def addh(l,k):
    out=[]; L=list(l)+[0]
    def rec(i,k,acc):
        if i==len(L):
            if k==0: out.append(tuple(x for x in acc if x)); 
            return
        cap=k if i==0 else min(k,L[i-1]-L[i])
        for a in range(cap+1): rec(i+1,k-a,acc+[L[i]+a])
    rec(0,k,[]); return out
def mult(bl):
    v={():1}
    for b in bl:
        n=defaultdict(int)
        for l,c in v.items():
            for e in (addh(l,b) if b>0 else [conj(x) for x in addh(conj(l),-b)]): n[e]+=c
        v=n
    return v
def parts(n,mx):
    if n==0: yield (); return
    for k in range(min(n,mx),0,-1):
        for r in parts(n-k,k): yield (k,)+r
c=[]
for a in range(11):
    for mu in parts(a,8):
        for nu in parts(10-a,8):
            if 1 in nu: continue
            bl=mu+tuple(-x for x in nu); o=prod(factorial(abs(x)) for x in bl)
            if o>50000: continue
            v=mult(bl); d=sum(G[l]*x for l,x in v.items())
            if d*d*o<4e9 and d<2500: c.append((d*d*o,d,bl,set(v)))
todo=set(G); 
while todo:
    best=max(c,key=lambda t:len(t[3]&todo)/t[0]**.5)
    new=best[3]&todo
    if not new: print("uncovered",todo);break
    print(len(new),flush=True); print(subprocess.run(["/root/lab/tmp/C/w4",str(best[1])]+[str(x) for x in best[2]],capture_output=True,text=True).stdout,flush=True)
    todo-=new
