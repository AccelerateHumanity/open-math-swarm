# weighted threshold families vs the four families of 2605.00996
from math import comb
import itertools
def poly(ws):
    p=[1]
    for w,a in ws:
        for _ in range(a):
            q=p+[0]*w
            for i,x in enumerate(p): q[i+w]+=x
            p=q
    return p
def ge(ws,T): return sum(poly(ws)[T:])
def four(m,s,l):
    n=(m+1)*s-l; c=s-l
    P=ge([(2,l-1),(1,n-l+1)],m+1)
    Pp=sum(comb(n,i) for i in range(m+1,n+1))+comb(m*l-1,m)
    q=m*s-c-1
    Q=ge([(2,q),(1,n-q)],2*m) if 0<=q<=n else 0
    W=sum(comb(m*s-1,i) for i in range(m,m*s))*2**(n-m*s+1)
    return dict(P=P,Pp=Pp,Q=Q,W=W)
import sys
viol=0
print("winner table")
for s in range(2,9):
  for m in range(1,9):
    row=[]
    for l in range(1,s):
        f=four(m,s,l);M=max(f.values())
        w="/".join(k for k in f if f[k]==M)
        if l<=(s+1)//2 and f['P']<M: row.append(f"{l}:{w}!!")
        else: row.append(f"{l}:{w}")
    print(s,m,row)
print("weights search")
for s in range(2,8):
  for m in range(1,8):
    for l in range(1,s):
      n=(m+1)*s-l
      if n>26: continue
      M=max(four(m,s,l).values()); best=(0,)
      W=5 if n<=14 else 4 if n<=20 else 3
      for a in itertools.product(range(n+1),repeat=W):
        if sum(a)>n: continue
        tot=sum((i+1)*x for i,x in enumerate(a)); T=tot//s+1
        if (T*s-1-tot)>0: continue
        # DP by binomials
        ws=[(i+1,x) for i,x in enumerate(a) if x]
        d={0:1}
        for w,x in ws:
            e={}
            for k,v in d.items():
                for j in range(x+1):
                    kk=min(T,k+w*j); e[kk]=e.get(kk,0)+v*comb(x,j)
            d=e
        v=d.get(T,0)*2**(n-sum(a))
        if v>best[0]: best=(v,a,T)
      if best[0]>M: print("BEATS",s,m,l,n,best,four(m,s,l),flush=True)
print("done")
