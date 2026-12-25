import sys; sys.path.insert(0,sys.path[0])
import lae,time,itertools; from lae import *
lae.setprime(60); P=lae.P
sg=lambda S:[tuple(x if x<P//2 else x-P for x in p) for p in S]
found=[]
for n in (4,5,6,7):
    g=[(a,b,1) for a in range(n) for b in range(n)]
    for N in (8,10):
        t=time.time(); r,S=solve(g,maxn=N,tl=100,planar=True); print('planar',n,N,r,S,round(time.time()-t,1),flush=True)
        if r=='FOUND' and sorted(S) not in [sorted(x) for x in found]: found.append(S)
    if len(found)>=3: break
# negative control: the planar sets must fail after moving one point
for A in found:
    B=A[:-1]+[(A[-1][0]+1,A[-1][1],1)]; print('A',len(A),checkcounts(A)[0],'perturbed',checkcounts(B)[0],flush=True)
KB={'K5':[-16,-9,9,12,16],'K12':[s*k for s in(1,-1) for k in (9,12,16)],'big':[s*k for s in(1,-1) for k in (27,36,48,64)],'pow2':[s*2**k for s in(1,-1) for k in range(5)],'smooth':[s*k for s in(1,-1) for k in (1,2,3,4,6,12)],'fib':[-3,-2,-1,1,2,3,4],'smooth2':[s*k for s in(1,-1) for k in (4,6,8,9,12,16,18)]}
for A in found:
  for kn,K in KB.items():
    for z0 in (0,1):
      cent=[(0,0)] if z0 else []
      ext=[(a%P,b%P,0) for a in range(-3,4) for b in range(-3,4)] if z0 else []
      pts=[(k*x%P,k*y%P,k%P) for k in K for x,y,_ in A]+ext
      for m in (None,38):
        t=time.time(); r,S=solve(pts,maxn=m,tl=100)
        print('cone',len(A),kn,z0,m,'pool',len(set(pts)),r,(len(S),sg(S)) if isinstance(S,list) else S,round(time.time()-t,1),flush=True)
