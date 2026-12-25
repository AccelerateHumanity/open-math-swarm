"""g(U,S): last-slot distribution, uniform over token orders (y last) with token(s)<token(u) for s in S,u>s"""
import itertools,random,sys
from fractions import Fraction as Fr
from collections import Counter
from show import rem
def rp(n,p,nm=2):
    R=[[random.random()<p and i<j and j>=nm for j in range(n)] for i in range(n)]
    for k in range(n):
        for i in range(n):
            for j in range(n): R[i][j]|=R[i][k] and R[k][j]
    return [[j for j in range(n) if R[i][j]] for i in range(n)]
random.seed(1);n=int(sys.argv[1]);shown=0
for t in range(int(sys.argv[2])):
    up=rp(n,random.choice([.3,.4,.5,.6]))
    for y in range(2,n):
        ms=[i for i in range(n) if y in up[i] and not any(i in up[j] for j in range(n))]
        if len(ms)<2: continue
        oth=[i for i in range(n) if i!=y]
        fin={}
        for s in itertools.permutations(range(1,n)):
            at=[0]*n;at[y]=n
            for i,a in zip(oth,s): at[i]=a
            b=list(at)
            for k in range(1,n): rem(up,b,b.index(k))
            fin[tuple(at)]=b.index(n)
        res={}
        for r in range(n):
          for S in itertools.combinations(oth,r):
            if any(not up[s] for s in S): continue
            c=Counter(f for a,f in fin.items() if all(a[s]<a[u] for s in S for u in up[s]))
            tot=sum(c.values())
            if tot: res[S]=tuple(str(Fr(c[m],tot)) for m in ms)
        if len(set(res.values()))>1 and shown<6:
            shown+=1;print(up,"y",y,"mins",ms);[print("   ",S,v) for S,v in res.items()]
