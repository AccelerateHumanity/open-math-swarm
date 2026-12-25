# split class c into (1,n-1) or (n-1,1). For b in P'' that is minimal over P, list mu''(a^p,b) along chain. Also for ALL b in P''.
import sys
from collections import Counter
sys.argv=[sys.argv[0]]+sys.argv[1:]
M=int(sys.argv[1])
src=open('el.py').read().split("Ps=[]")[0]; exec(src)
def mobius(P):
    E,lt,cov=P;n=len(E);gt=[[] for _ in range(n)]
    for i in range(n):
        for j in lt[i]: gt[j].append(i)
    mu={}
    for b in range(n):
        row={b:1}
        for a in reversed(gt[b]): pass
        for a in sorted(gt[b],reverse=True):
            s=0
            for z in lt[a]:
                if z in row: s+=row[z]
            row[a]=-s
        for a,v in row.items(): mu[a,b]=v
    return mu
st=Counter();ex={}
for m in range(3,M+1):
  for A in forests(m):
    for mu in mults(m):
      for c,n in enumerate(mu):
        if n<2: continue
        for side in (0,1):
          mu2=mu[:c]+([1,n-1] if side==0 else [n-1,1])+mu[c+1:]
          if side==1 and n==2: continue
          P=poset(A,mu2);E=P[0];mo=mobius(P)
          pi=[tuple(v if v<=c else v-1 for v in y) for y in E]
          cl={}
          for i,y in enumerate(pi): cl.setdefault(y,[]).append(i)  # ordered by inversions = chain
          for b in range(len(E)):
            bmin=cl[pi[b]][0]==b
            for y,ch in cl.items():
              seq=[mo.get((a,b),0) for a in ch]; nz=[s for s in seq if s]
              alt=all(p==-q for p,q in zip(nz,nz[1:]))
              lst=max([i for i,a in enumerate(ch) if (a,b) in mo],default=-1)
              if not nz: continue
              fs=[i for i,s in enumerate(seq) if s]; k=(side,bmin,tuple(lst-i for i in fs)); st[k]+=1; ex.setdefault(k,(A,mu,c,E[b],y,seq))
for k in sorted(st): print(k,st[k],ex[k])
