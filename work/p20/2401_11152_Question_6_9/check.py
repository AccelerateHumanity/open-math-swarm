"""Independent check on random glued complexes: k <= (3m+2-s)/4 for connected complexes with s>0 unglued facets,
4 f0 <= 3 f4 + 14 for closed connected ones. Gluings biased towards many vertices (hill climbing)."""
import random
random.seed(1)
def vertices(m,gl):
    par=list(range(5*m))
    def f(x):
        while par[x]!=x: par[x]=par[par[x]]; x=par[x]
        return x
    bd={(a,i) for a in range(m) for i in range(5)}
    for (a,i),(b,j),p in gl:
        bd-={(a,i),(b,j)}
        R=[x for x in range(5) if x!=i]; Q=[x for x in range(5) if x!=j]
        for x,y in zip(R,p): par[f(5*a+x)]=f(5*b+Q[y])
    cl={f(x) for x in range(5*m)}
    b={f(5*a+x) for a,i in bd for x in range(5) if x!=i}
    c=list(range(m))
    for (a,i),(b2,j),p in gl:
        u,v=c[a],c[b2]; c=[v if t==u else t for t in c]
    return len(cl),len(cl-b),len(set(c))==1
tests=conn=0; tight=0; tc=0; best={}
for run in range(6000):
    m=random.randint(1,10); s=random.choice([0,1,2,3,4,5,6]); 
    if (5*m-s)%2 or s>3*m+2: continue
    F=[(a,i) for a in range(m) for i in range(5)]; random.shuffle(F)
    def pm(): p=list(range(4)); random.shuffle(p); return p
    gl=[(F[2*t],F[2*t+1],pm()) for t in range((5*m-s)//2)]; free=F[5*m-s:]
    cur=-99
    for step in range(250):
        g=[x for x in gl]
        if random.random()<.5 and len(g)>1:
            x,y=random.sample(range(len(g)),2); A,B=g[x],g[y]
            g[x]=(A[0],B[0],pm()); g[y]=(A[1],B[1],pm())
        elif g:
            x=random.randrange(len(g)); g[x]=(g[x][0],g[x][1],pm())
        f0,k,c=vertices(m,g); tests+=1
        sc=(f0 if s==0 else k)-(0 if c else 3)
        if sc>=cur or random.random()<.05: cur=sc; gl=g
        if not c: continue
        conn+=1
        if s: assert 4*k<=3*m+2-s,(m,g); tight+=4*k==3*m+2-s
        else:
            assert 4*f0<=3*m+14,(m,g); tc+=4*f0==3*m+14; best[m]=max(best.get(m,0),f0)
print("complexes",tests,"connected",conn,"tight with boundary",tight,"tight closed",tc,"best closed f0 found",best)
