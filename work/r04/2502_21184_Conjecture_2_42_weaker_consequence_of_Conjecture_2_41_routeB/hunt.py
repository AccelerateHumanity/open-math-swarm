# Try to realise an induced 6-cycle in the conflict graph (3 vertical swaps V1,V2,V3, 3 pairs of equal values)
import random,itertools,sys
# letters of a, left to right
names=['g','al','V1h','V1l','be','V2h','V2l','al','V3h','V3l','g','be']
from collections import Counter
def run(order,blocks,names,seed,tries):
    # order: values from low to high (class names)
    R=random.Random(seed); m=len(names); val={x:i for i,x in enumerate(order)}
    a=[val[x] for x in names]; K=len(order)
    cnt=Counter(a); base={}; s=0
    for v in range(K): base[v]=s; s+=cnt[v]
    def reg(d):
        left=dict(cnt); r=[]
        for v in d: left[v]-=1; r.append(base[v]+left[v])
        return r
    def D(x,y): # y rank deficit relative x on grid (n,t)
        out=[]; dcol=[0]*(m+1)
        for n in range(m-1):
            for t in range(x[n]+1): dcol[t]+=1
            for t in range(y[n]+1): dcol[t]-=1
            out.append(dcol[:])
        return out
    ra=reg(a); cls=[k for k in range(K) if cnt[k]==2]
    def inQ(d): return all(d[i]>=d[i+1] for i in blocks)
    # 64 elements of the double coset
    F=[]
    for A in itertools.product([0,1],repeat=len(blocks)):
        for B in itertools.product([0,1],repeat=len(cls)):
            x=ra[:]
            for f,k in zip(B,cls):
                if f:
                    i=x.index(base[k]);j=x.index(base[k]+1);x[i],x[j]=x[j],x[i]
            for f,i in zip(A,blocks):
                if f:x[i],x[i+1]=x[i+1],x[i]
            F.append((sum(A)+sum(B),D(ra,x)))
    # crossings
    spots=[]
    for i in blocks:
        for k in cls:
            t=base[k]+1; p=ra.index(t); q=ra.index(t-1)
            if p<i and q>i+1 and ra[i]>t and ra[i+1]<t-1: spots.append((i,t))
    best=0;seen=Counter()
    for _ in range(tries):
        b=a[:]
        while True:
            db=D(ra,reg(b))
            nb=[]
            for i in range(m):
                for j in range(i+1,m):
                    if b[i]>b[j]:
                        c=b[:];c[i],c[j]=c[j],c[i]
                        if inQ(c):
                            dc=D(ra,reg(c))
                            if all(dc[n][t]<=1 for n,t in spots): nb.append(c)
            if not nb: break
            b=R.choice(nb)
            db=D(ra,reg(b))
            c=sum((-1)**l for l,dx in F if all(dx[n][t]<=db[n][t] for n in range(m-1) for t in range(m)))
            seen[c]+=1
            if abs(c)>1 and abs(c)>best:
                best=abs(c);print('HIT c=',c,'a=',a,'b=',b,'blocks',blocks,flush=True)
    return spots,seen
if __name__=='__main__':
    low=['V1l','V2l','V3l']
    for order in (['V3l','V2l','V1l','be','al','V2h','g','V1h','V3h'],['V1l','V2l','V3l','be','al','V2h','g','V3h','V1h'],['V3l','V2l','be','V1l','al','V2h','g','V1h','V3h'],['V2l','V3l','be','V1l','al','V2h','g','V3h','V1h']):
        print(order,run(order,[2,5,8],names,1,60),flush=True)
