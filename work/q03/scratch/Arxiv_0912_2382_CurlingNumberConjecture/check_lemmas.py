# Finite sanity checks of Lemma 2 (excursions) and the step inequality on orbits before the first 1.
import random
def cn(w,start=0):
    n=len(w)-start;best=1 if n>0 else 0
    for p in range(1,n//2+1):
        if (best+1)*p>n: break
        r=0
        N=len(w)
        while N-1-r-p>=start and w[N-1-r]==w[N-1-r-p]: r+=1
        best=max(best,r//p+1)
    return best
def A(a,L):
    w=[]
    while len(w)<L: w.append(max(a,cn(w)))
    return w
P={a:A(a,400) for a in range(2,8)}
print("first 5 in A3 at",P[3].index(5)+1,"first 4 in A2 at",P[2].index(4)+1)
random.seed(1);tested=0;ge3=0;maxlen=0;orb=0
for it in range(60000):
    al=random.choice([[2,3],[2,3],[2,3,4],[3,4],[2,3,4,5],[1,2,3]])
    b=[random.choice(al) for _ in range(random.randint(1,14))]
    s=b*random.randint(1,4)+[random.choice(al) for _ in range(random.randint(0,3))]
    n=len(s);x=s[:]
    while len(x)<n+300:
        c=cn(x)
        x.append(c)
        if c==1: break
    orb+=1
    for i in range(n+1,len(x)):
        assert x[i]<=x[i-1]+1
    for a in range(2,7):
        for e in range(n,len(x)):
            if x[e]<a:
                t=0
                while e+t+1<len(x) and x[e+t+1]>=a: t+=1
                if t:
                    assert x[e+1:e+1+t]==P[a][:t],(s,a,e)
                    tested+=1;maxlen=max(maxlen,t)
print("orbits",orb,"excursions checked",tested,"longest",maxlen)
