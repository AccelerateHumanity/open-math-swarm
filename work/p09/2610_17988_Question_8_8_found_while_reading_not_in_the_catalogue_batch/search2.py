# Free joins of Clarke Ex 5.6 / 5.7 / Ziegler R(Q) with each other: phi multiplies, p and q add.
from search1 import pmul, padd, effset
def rmul(u,v): return (padd(pmul(u[0],v[0]),pmul(u[1],v[1])), padd(pmul(u[0],v[1]),pmul(u[1],v[0])))
base={'5.6':(([1,0,1,0,1],[0,1,-1,1]),4,3),'5.7':(([1,0,1,1],[0,1,-1,1]),5,2),
      'Z8':(([1,0,1,0,1],[0,1,-1,1]),8,1)}
import itertools
for k in range(1,5):
    for combo in itertools.combinations_with_replacement(sorted(base),k):
        phi=([1],[0]);p=q=0
        for c in combo:
            (u,pp,qq)=base[c]; phi=rmul(phi,u); p+=pp; q+=qq
        print(combo,'p,q',p,q,'E<=15',effset(phi[0],phi[1],p,q,15),flush=True)
