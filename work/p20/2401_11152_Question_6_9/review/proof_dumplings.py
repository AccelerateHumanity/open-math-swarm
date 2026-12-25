"""Dumplings D_k^4 rebuilt from the paper's text (DSB1 = Table 6.1): f4=4k+6, f0=3k+6 expected; doubled simplex;
then a hill climb among closed connected complexes starting at dumplings, testing 4 f0 <= 3 f4 + 14."""
import random
random.seed(7)
def stats(n,gl):
    p=list(range(5*n)); c=list(range(n))
    def f(p,x):
        while p[x]!=x: p[x]=p[p[x]]; x=p[x]
        return x
    used=set()
    for (a,i),(b,j),q in gl:
        assert (a,i)!=(b,j) and (a,i) not in used and (b,j) not in used and q[i]==j; used|={(a,i),(b,j)}
        c[f(c,a)]=f(c,b)
        for x in range(5):
            if x!=i: p[f(p,5*a+x)]=f(p,5*b+q[x])
    assert len(used)==5*n
    return len({f(p,x) for x in range(5*n)}),len({f(c,x) for x in range(n)})
# DSB1: tet 0124 -> (3124), tet 0134 -> (0234); boundary facet 4 (tet 0123)
def dsb(a): return [((a,3),(a,0),[3,1,2,0,4]),((a,2),(a,1),[0,2,1,3,4])]
def dumpling(k):
    n=1; gl=[]; free=[(0,i) for i in range(5)]
    for _ in range(k):
        c,i=free.pop(random.randrange(len(free))); b=n; n+=1
        q=list(range(5)); q[i],q[4]=4,i; gl.append(((c,i),(b,4),q)); free+=[(b,j) for j in range(4)]
    for c,i in free:
        q=list(range(5)); q[i],q[4]=4,i; gl+= [((c,i),(n,4),q)]+dsb(n); n+=1
    return n,gl
for k in list(range(0,12))+[50,200]:
    n,g=dumpling(k); f0,c=stats(n,g); assert (n,f0,c)==(4*k+6,3*k+6,1),(k,n,f0,c)
print("dumplings ok: f4=4k+6, f0=3k+6 for k=0..11,50,200")
idp=[((0,i),(1,i),[0,1,2,3,4]) for i in range(5)]; print("double of simplex",stats(2,idp))
def rnd(i,j):
    r=[x for x in range(5) if x!=j]; random.shuffle(r); r.insert(i,j); return r
best={};N=0
for run in range(400):
    k=random.randint(0,3)
    n,g=dumpling(k) if run%4 else (2,idp)
    # connected sum with the double of a simplex: remove, sew in, giving further starting points
    cur=stats(n,g)[0]
    for step in range(1500):
        h=list(g); u,v=random.sample(range(len(h)),2); A,B=h[u],h[v]
        r=random.random()
        if r<.4: h[u]=(A[0],A[1],rnd(A[0][1],A[1][1]))
        else:
            X,Y=(B[0],B[1]) if r<.7 else (B[1],B[0])
            h[u]=(A[0],X,rnd(A[0][1],X[1])); h[v]=(A[1],Y,rnd(A[1][1],Y[1]))
        f0,c=stats(n,h); 
        if c>1: continue
        N+=1; assert 4*f0<=3*n+14,(n,h); best[n]=max(best.get(n,0),f0)
        if f0>=cur or random.random()<.03: cur=f0; g=h
print("closed connected tested",N,"best f0 by f4",sorted(best.items()),"bounds",[(n,(3*n+14)//4) for n in sorted(best)])
