import sys; sys.argv=['x','3','1','1']
src=open('kostka.py').read().split("import time")[0]; exec(src)
import random,time
import importlib
random.seed(int(5)); t0=time.time(); cnt=0; low=[]
from collections import OrderedDict
def Edeg(lam,nu,D):
    return E(lam,tuple(sorted(nu)),D)
while time.time()-t0<500:
    h=random.choice([4,5,5,5,6]); D=(h-1)*(h-2)//2
    if h==6: mx=2
    else: mx=random.choice([2,3,4]) if h==4 else random.choice([1,2,2,3])
    r=random.randint(1,h-1)
    top=random.randint(1,mx); lam=[top]*r+sorted([random.randint(0,top) for _ in range(h-r)],reverse=True); lam[-1]=0 if r<h else lam[-1]
    tot=sum(lam); nu=[0]*h
    for _ in range(tot): nu[random.randrange(h)]+=1
    if K(lam,nu)==0: continue
    J=random.sample(range(h),r)
    l2=tuple(x+(i<r) for i,x in enumerate(lam)); n2=[x+(i in J) for i,x in enumerate(nu)]
    if h==6 and sum(l2)>11: continue
    # reduce degree by trying growing D with check
    def poly(l,n):
        n=tuple(sorted(n)); vals=[K([N*x for x in l],[N*x for x in n]) for N in range(3)]
        d=1
        while True:
            c=interp(vals[:d+1]); 
            while len(vals)<d+3: N=len(vals); vals.append(K([N*x for x in l],[N*x for x in n]))
            if all(sum(cc*N**i for i,cc in enumerate(c))==vals[N] for N in (d+1,d+2)): return c
            d+=1
    a=poly(l2,n2); b=poly(lam,nu); b=b+[F(0)]*(len(a)-len(b)); a=a+[F(0)]*(len(b)-len(a))
    d=[x-y for x,y in zip(a,b)]; cnt+=1
    if min(d)<0: print("BAD",lam,nu,r,J,[str(x) for x in d],flush=True)
print("tested",cnt)
