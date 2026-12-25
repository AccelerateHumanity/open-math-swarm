# minimise b (keeping |sum over the 64-element fibre| >= 2), over several orders of letters
import random,itertools,sys
from collections import Counter
from hunt import names as N0
from verify import interval,mobius
def setup(order,names,blocks):
    m=len(names); val={x:i for i,x in enumerate(order)}; a=[val[x] for x in names]
    cnt=Counter(a); K=len(order); base=[];s=0
    for v in range(K): base.append(s); s+=cnt[v]
    def reg(d):
        left=dict(cnt); r=[]
        for v in d: left[v]-=1; r.append(base[v]+left[v])
        return r
    def leq(x,y):
        col=[0]*(m+1)
        for n in range(m-1):
            for t in range(x[n]+1): col[t]+=1
            for t in range(y[n]+1): col[t]-=1
            if min(col)<0: return False
        return True
    ra=reg(a); F=[]
    cls=[k for k in range(K) if cnt[k]==2]
    for A in itertools.product([0,1],repeat=len(blocks)):
        for B in itertools.product([0,1],repeat=len(cls)):
            x=ra[:]
            for f,k in zip(B,cls):
                if f:
                    i=x.index(base[k]);j=x.index(base[k]+1);x[i],x[j]=x[j],x[i]
            for f,i in zip(A,blocks):
                if f:x[i],x[i+1]=x[i+1],x[i]
            F.append(((-1)**(sum(A)+sum(B)),x))
    def c(b):
        rb=reg(b); return sum(s for s,x in F if leq(x,rb))
    return a,reg,leq,c
def inQ(d,blocks): return all(d[i]>=d[i+1] for i in blocks)
def lowers(b,blocks,a,reg,leq):
    m=len(b);ra=reg(a)
    for i in range(m):
        for j in range(i+1,m):
            if b[i]<b[j]:
                x=b[:];x[i],x[j]=x[j],x[i]
                if inQ(x,blocks) and leq(ra,reg(x)): yield x
def shrink(a,b,blocks,reg,leq,c,R,rounds=30):
    best=None
    for _ in range(rounds):
        x=b[:]
        while True:
            L=list(lowers(x,blocks,a,reg,leq));R.shuffle(L)
            # allow double steps
            nx=next((y for y in L if abs(c(y))>1),None)
            if nx is None:
                for y in L:
                    nx=next((z for z in lowers(y,blocks,a,reg,leq) if abs(c(z))>1),None)
                    if nx: break
            if nx is None: break
            x=nx
        inv=lambda r:sum(r[i]<r[j] for i in range(len(r)) for j in range(i+1,len(r)))
        k=inv(reg(x))-inv(reg(a))
        if best is None or k<best[0]: best=(k,x)
    return best
if __name__=='__main__':
    R=random.Random(5)
    for order,b in ((['V3l','V2l','V1l','be','al','V2h','g','V1h','V3h'],[0,4,6,1,3,5,2,4,7,3,6,8]),(['V1l','V2l','V3l','be','al','V2h','g','V3h','V1h'],[0,4,6,1,3,5,2,4,7,3,6,8]),(['V3l','V2l','be','V1l','al','V2h','g','V1h','V3h'],[0,4,6,3,2,5,1,4,7,2,6,8]),(['V2l','V3l','be','V1l','al','V2h','g','V3h','V1h'],[2,4,6,0,3,5,1,4,7,2,6,8])):
        blocks=[2,5,8]; a,reg,leq,c=setup(order,N0,blocks)
        k,x=shrink(a,b,blocks,reg,leq,c,R)
        S=[(i,i+1) for i in blocks]; I=interval(a,x,S)
        print(a,x,'rank diff',k,'c',c(x),'size',len(I),'mu',mobius(a,x,S)[1] if len(I)<20000 else None,flush=True)
