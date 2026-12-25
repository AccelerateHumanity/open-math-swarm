from dt import *;import time
c=lambda n,p=0,r=1:[(r*np.cos(p+2*np.pi*j/n),r*np.sin(p+2*np.pi*j/n)) for j in range(n)]
import itertools
def lift(P,z):return [tuple(p)+(z,) for p in P]
A=lift(c(4),0)+lift(c(4,np.pi/4),1)
cube=list(itertools.product([-1,1],repeat=3));oc=[tuple(s*(i==j) for i in range(3)) for j in range(3) for s in(1,-1)]
penp=lift(c(5),0)+lift(c(5),1);penbi=lift(c(5),0)+[(0,0,1),(0,0,-1)];pencone=lift(c(5),0)+[(0,0,1)]
for nm,b in dict(pent=c(5),hept=c(7),cube=cube,octa=oc,anti=A,penprism=penp,penbi=penbi,pencone=pencone,cube4=list(itertools.product([-1,1],repeat=4))).items():
    t=time.time();r=d(b,300,full=True);v=np.sort(r[2]);print(nm,v[[0,1,5,20,60,150]].round(6),round(time.time()-t,2),flush=True)
