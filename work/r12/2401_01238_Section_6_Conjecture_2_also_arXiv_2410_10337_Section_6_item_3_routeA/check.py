# numerical check of the theorem: random (multi)graphs, half degree 2, half degree 3,
# with loops, half-loops, multi-edges. Not part of the proof.
import numpy as np, random
r0=max(np.roots([1,0,-1,-2]).real); z=1/r0; c=2*z/(1+z*z)
best=9; tight=0; cnt=0
for trial in range(20000):
    n=random.randint(1,7); deg=[2]*n+[3]*n
    st=[v for v,d in enumerate(deg) for _ in range(d)]; m=len(st)
    p=list(range(m)); random.shuffle(p); k=random.choice([0,0,1,2,3])
    if (m-k)%2: k+=1
    inv=list(range(m))
    for i in range(k,m-1,2): inv[p[i]]=p[i+1]; inv[p[i+1]]=p[i]
    h=[st[inv[e]] for e in range(m)]
    B=np.array([[1. if (h[e]==st[f] and f!=inv[e]) else 0. for f in range(m)] for e in range(m)])
    seen={0}; s=[0]
    while s:
        a=s.pop()
        for e in range(m):
            if st[e]==a and h[e] not in seen: seen.add(h[e]); s.append(h[e])
    if len(seen)<2*n: continue
    cnt+=1
    rho=max(abs(np.linalg.eigvals(B))); assert rho>r0-1e-7,(rho,st,inv)
    m22=sum(st[e]<n and h[e]<n for e in range(m))
    x=np.array([c]*n+[1.]*n); A=np.zeros((2*n,2*n))
    for e in range(m): A[st[e],h[e]]+=1
    Q=np.eye(2*n)-z*A+z*z*np.diag([d-1 for d in deg])
    assert abs(x@Q@x + z*m22*(1-c)**2)<1e-9
    good=m22==0 and all(sum(st[e]==v and h[e]>=n for e in range(m))==1 for v in range(n,2*n))
    assert (rho<r0+1e-6)==good,(rho,good)
    tight+=good
    if not good: best=min(best,rho)
print("rho0",r0,"graphs",cnt,"equality cases",tight,"smallest non-equality",best)
