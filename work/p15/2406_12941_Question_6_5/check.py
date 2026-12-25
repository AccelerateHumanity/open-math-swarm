# checks a_k(n) = sum over run patterns c (of the set of used spots) of w_k(c)*C(n+1-|c|, #runs)  for n>=m-1
import itertools, collections
from math import comb
def stats(a,t,n):
    p=[]
    for i,x in enumerate(a):
        occ=set(p[max(0,i-t):i])
        while x in occ: x+=1
        if x>n: return None
        p.append(x)
    U=sorted(set(p)); runs=[]
    for u in U:
        if u-1 in U: runs[-1]+=1
        else: runs.append(1)
    return sum(x==y for x,y in zip(a,p)), tuple(runs)
def data(m,t,n):
    C=collections.Counter()
    for a in itertools.product(range(1,n+1),repeat=m):
        s=stats(a,t,n)
        if s: C[s]+=1
    return C
bad=0
for m,top in ((2,9),(3,9),(4,9),(5,9)):
  for t in range(1,m+2):
    # every pattern with |c|<=m, r runs fits in n=2m-1 spots; read the weights off there
    D=data(m,t,2*m-1); w={}
    for (k,c),v in D.items():
        q,r=divmod(v,comb(2*m-sum(c),len(c))); bad+=(r!=0); w[k,c]=q
        bad+= len(c)>k
    for k in range(1,m+1): bad+= not any(kk==k and len(c)==k for kk,c in w)
    for n in range(m-1,top+1 if m<5 else 8):
        E=data(m,t,n)
        for k in range(1,m+1):
            lhs=sum(v for (kk,c),v in E.items() if kk==k)
            rhs=sum(v*comb(n+1-sum(c),len(c)) for (kk,c),v in w.items() if kk==k)
            bad+= lhs!=rhs
    print(m,t,"bad so far",bad)
