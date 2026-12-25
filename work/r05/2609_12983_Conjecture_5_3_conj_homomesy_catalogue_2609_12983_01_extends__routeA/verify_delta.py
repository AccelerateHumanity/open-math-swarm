"""Conjecture 5.3 for every delta, straight from the definitions (rotations, order, join labels, Row)."""
import sys
from itertools import product
from math import gcd
from verify import paths,orbits
def rot(w,d):
    out=[]
    for i in range(len(w)-1):
        if w[i]==0 and w[i+1]==1:
            k=sum(w[:i]);alt=0
            for j in range(i+1,len(w)):
                if w[j]: k+=1;alt+=d[k-1]
                else: alt-=1
                if alt==0: out.append(w[:i]+w[i+1:j+1]+(0,)+w[j+1:]);break
            else: raise Exception
    return out
def check(a,b,d,P):
    up={p:rot(p,d) for p in P};ge={}
    def G(p):
        if p not in ge:
            s={p}
            for q in up[p]: s|=G(q)
            ge[p]=s
        return ge[p]
    for p in P:G(p)
    le={p:{q for q in P if p in ge[q]} for p in P}
    def join(x,y):
        c=ge[x]&ge[y]; m=[z for z in c if c<=ge[z]]; assert len(m)==1; return m[0]
    cov={x:[y for y in ge[x] if y!=x and len(ge[x]&le[y])==2] for x in P}
    U={x:set() for x in P};D={x:set() for x in P}
    for y in P:
        for x in cov[y]:
            J=[j for j in P if join(j,y)==x]; m=[j for j in J if all(k in ge[j] for k in J)]; assert len(m)==1
            U[y].add(m[0]);D[x].add(m[0])
    inv={}
    for x in P: assert frozenset(D[x]) not in inv; inv[frozenset(D[x])]=x
    dd={x:sum(x in cov[y] for y in P) for x in P}
    for x in P: assert dd[x]==len(D[x])
    row=lambda x:inv[frozenset(U[x])]
    for o in orbits(P,row): assert sum(dd[x] for x in o)*(a+b-1)==(a-1)*(b-1)*len(o)
for a in range(1,6):
    for b in range(a+1,13):
        P=paths(a,b)
        if gcd(a,b)>1 or len(P)>int(sys.argv[1]): continue
        nu=[b*i//a-b*(i-1)//a for i in range(1,a+1)]; c=0
        for d in product(*[range(v+1) for v in nu]): check(a,b,d,P);c+=1
        print(a,b,nu,len(P),"all",c,"delta ok",flush=True)
