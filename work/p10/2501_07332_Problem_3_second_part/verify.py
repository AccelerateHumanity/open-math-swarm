"""Direct check, straight from the definition, of representations on N points obtained from Comer
colourings of F_p by deleting points. Also deletes greedily (random order) to see how far N can go down."""
import random, sys
def comer(m,p,g):
    col={};x=1
    for k in range(p-1): col[x]=k%m; x=x*g%p
    return [[-1 if i==j else col[(i-j)%p] for j in range(p)] for i in range(p)]
def is_rep(V,c,m):
    V=list(V); seen=set()
    for x in V:
        for y in V:
            if x==y: continue
            if c[x][y]!=c[y][x]: return False
            seen.add(c[x][y])
            have={(c[x][z],c[z][y]) for z in V if z!=x and z!=y}
            k=c[x][y]
            if have!={(a,b) for a in range(m) for b in range(m) if not(a==b==k)}: return False
    return len(seen)==m
def is_pp(n):
    d=2
    while n%d: d+=1
    while n%d==0: n//=d
    return n==1
def greedy(m,p,c,rng):
    V=set(range(p)); w={}
    for x in V:
        for y in V:
            if x!=y:
                t=[0]*(m*m)
                for z in V:
                    if z!=x and z!=y: t[c[x][z]*m+c[z][y]]+=1
                w[x,y]=t
    sizes=[]; order=list(V)[1:]; rng.shuffle(order); order=[0]+order
    for z in order:
        U=V-{z}
        if all(x==y or w[x,y][c[x][z]*m+c[z][y]]>=2 for x in U for y in U):
            V=U
            for x in U:
                for y in U:
                    if x!=y: w[x,y][c[x][z]*m+c[z][y]]-=1
            sizes.append(len(V))
    assert is_rep(V,c,m)
    return sizes
rng=random.Random(1)
for m,p,g in [(3,13,2),(4,41,6),(5,71,7),(5,101,2),(6,157,5),(6,277,5)]:
    c=comer(m,p,g)
    print(m,p,"full:",is_rep(range(p),c,m),"minus one point:",is_rep(range(1,p),c,m),"N=",p-1,"prime power" if is_pp(p-1) else "NOT prime power",flush=True)
    best=min((greedy(m,p,c,rng) for _ in range(200 if p<50 else 30 if p<110 else 2)),key=lambda s:s[-1] if s else 999)
    if best: print("   deletion chain reaches",best[-1],"points; all sizes",best[-1],"to",p-1,"occur",flush=True)
