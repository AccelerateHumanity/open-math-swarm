from radio import *
import time
for k,m in [(3,1),(3,2),(3,3),(3,4),(3,6),(3,8),(5,1),(5,2),(5,3),(5,4),(7,1),(7,2),(4,3),(6,1),(6,2)]:
    conj=((k+1)**2+1)//2*m
    for n in (2*k,3*k,4*k+1,6*k+1,9*k):
        t=time.time(); r=solve(k,m,conj-1,n,False,90)
        print(k,m,'H',conj-1,'n',n,'SAT' if r else r,round(time.time()-t,1),flush=True)
        if r is False or r is None: break
