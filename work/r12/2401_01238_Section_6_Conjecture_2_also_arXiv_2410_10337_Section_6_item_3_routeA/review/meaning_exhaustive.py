# Independent check of the MEANING of the Lean definitions: enumerate every inversion
# (involution) on the directed edges for n = 1, 2 vertices of each degree (all graphs of
# D(H23) with 2 or 4 vertices, half-loops, whole-loops and multi-edges included),
# compute rho from B exactly as in the Lean file, and compare with ball growth for H23.
import numpy as np
r0=max(r.real for r in np.roots([1,0,-1,-2]) if abs(r.imag)<1e-12)
def involutions(l):
    if not l: yield {}; return
    a=l[0]
    for r in involutions(l[1:]): yield {a:a,**r}
    for i in range(1,len(l)):
        for r in involutions(l[1:i]+l[i+1:]): yield {a:l[i],l[i]:a,**r}
def B_of(t,inv):
    m=len(t); return np.array([[1. if t[inv[f]]==t[e] and e!=inv[f] else 0. for e in range(m)] for f in range(m)])
def rho(t,inv): return max(abs(np.linalg.eigvals(B_of(t,inv))))
def conn(t,inv,N):
    s={0}; q=[0]
    while q:
        a=q.pop()
        for e in range(len(t)):
            b=t[inv[e]]
            if t[e]==a and b not in s: s.add(b); q.append(b)
    return len(s)==N
print("rho0 =",repr(r0))
for n in (1,2):
    t=[v for v in range(2*n) for _ in range(2 if v<n else 3)]
    vals={}; c=0
    for inv in involutions(list(range(5*n))):
        if not conn(t,inv,2*n): continue
        c+=1; k=round(rho(t,inv),6); vals[k]=vals.get(k,0)+1
    print("n",n,"connected labelled structures",c,"values",sorted(vals.items())[:6]); assert min(vals)>r0-1e-5
# Lean's H23
tail=[1,1,0,1,0]; head=[1,0,1,0,1]; inv=[0,2,1,4,3]
assert all(head[inv[e]]==tail[e] and inv[inv[e]]==e for e in range(5))
B=B_of(tail,inv); print("rho(H23)",rho(tail,inv))
w=np.ones(5)
for i in range(400):
    w=B@w; s=w.sum(); w/=s
print("walk growth H23",s)
# K4 minus an edge (simple graph)
E=[(0,1),(0,2),(0,3),(1,2),(1,3)]; t=[];iv={}
for a,b in E: iv[len(t)]=len(t)+1; iv[len(t)+1]=len(t); t+=[a,b]
print("rho(K4-e)",rho(t,iv))
