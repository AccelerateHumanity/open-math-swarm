# Phi(state; schedule): continuations. state = ordered occupied spots oldest first.
# test: Phi(A+[p]) >= Phi(A+[q]), q = first free spot after p (p not in A)
import itertools,sys
from functools import lru_cache
n=int(sys.argv[1]);S=int(sys.argv[2]);K=int(sys.argv[3])
@lru_cache(None)
def Phi(st,sch):
    if not sch: return 1
    st=st[len(st)-sch[0]:];occ=set(st);a=0;r=0
    for s in range(1,n+1):
        a+=1
        if s in occ: continue
        r+=a*Phi(st+(s,),sch[1:]);a=0
    return r
def scheds(k,L):
    if L==0: yield ();return
    for t in range(k+1):
        for r in scheds(t+1,L-1): yield (t,)+r
bad=0;tot=0;ex=[]
for k in range(0,K+1):
  for L in range(1,S+1):
    for sch in scheds(k+1,L):
      for A in itertools.permutations(range(1,n+1),k):
        for p in range(1,n+1):
          if p in A: continue
          q=p+1
          while q in A:q+=1
          if q>n: continue
          tot+=1
          x,y=Phi(A+(p,),sch),Phi(A+(q,),sch)
          if x<y:
            bad+=1
            if len(ex)<12: ex.append((A,p,q,sch,x,y))
print(n,S,K,tot,bad);print(*ex,sep="\n")
