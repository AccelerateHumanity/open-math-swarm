# test conj:sigma t<=e-1+sigma and conj:R on Backelin / random few-generator semigroups
import heapq,random,sys,bisect
def inv(gens):
    gens=sorted(set(gens));m=gens[0]
    d=[None]*m;h=[(0,0)];d[0]=0
    while h:
        x,r=heapq.heappop(h)
        if d[r]<x: continue
        for g in gens[1:]:
            y=x+g;s=y%m
            if d[s] is None or y<d[s]: d[s]=y;heapq.heappush(h,(y,s))
    if None in d: return None
    # min gens
    mg=[g for g in gens if g==m or (d[g%m]==g and all(d[(g-x)%m]>g-x for x in d if x and x<g))]
    # pf: maximal of Apery
    mx=[]
    for w in d:
        if all(d[(w+g)%m]!=w+g for g in mg[1:]): mx.append(w-m)
    mx.sort();F=mx[-1]
    lam=[sum((f-w)//m+1 for w in d if w<f) for f in mx]  # f not in S
    g=sum(w//m for w in d)
    n=lam[-1];t=len(mx);e=len(mg)
    sig=sum(n-l for l in lam)
    dd=t+1-e
    R=sum(lam)-g-sum(lam[:max(dd,0)])
    return dict(e=e,t=t,n=n,F=F,g=g,sigma=sig,slack=e-1+sig-t,R=R if t>=e else None,W=e*n-F-1,gens=mg)
if __name__=="__main__":
    for n in range(2,7):
        for r in range(1,3*n+6):
            s=r*(3*n+2)+3
            a=inv([s,s+3,s+3*n+1,s+3*n+2])
            if a and a['t']>=5: print('B',n,r,{k:a[k] for k in('e','t','n','sigma','slack','R','W')})
    random.seed(1);best={}
    import time;T=time.time();mins=9;minR=1e9
    while time.time()-T<100:
        m=random.randint(5,150);k=random.randint(3,6);w=random.choice([m//3+3,m,2*m,4*m]);
        a=inv([m]+[m+random.randint(1,w) for _ in range(k)])
        if a and a['t']>=a['e']:
            if a['slack']<=mins and a['slack']<4: mins=a['slack'];print('sl',a)
            if a['R']/a['n']<minR: minR=a['R']/a['n'];print('R',a)
