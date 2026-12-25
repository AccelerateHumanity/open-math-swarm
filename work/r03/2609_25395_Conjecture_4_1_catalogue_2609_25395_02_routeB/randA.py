import sys,random,time
from affA import run,refl,path
n=int(sys.argv[1]);L=int(sys.argv[2]);T=float(sys.argv[3]);random.seed(int(sys.argv[4]))
H=n*(L+3)
def closure(G):
    # sets lev[(a,b)] = set of allowed k: root i=a -> j=b+k n  (a!=b), j>i
    lev={(a,b):set() for a in range(n) for b in range(n) if a!=b}
    K=L+3
    for i,j in G: lev[(i,j%n)].add(j//n)
    ch=True
    while ch:
        ch=False
        for (a,b),s in lev.items():
            if not s: continue
            lo,hi=min(s),max(s)
            o=lev[(b,a)]
            if o: hi=K
            if hi-lo+1!=len(s): s.update(range(lo,hi+1)); ch=True
            for c in range(n):
                if c!=a and c!=b and lev[(b,c)]:
                    t=lev[(a,c)]
                    for x in s:
                        for y in lev[(b,c)]:
                            if x+y<=K and x+y not in t: t.add(x+y); ch=True
    return lev
t0=time.time();N=0;R=0;nontriv=0
while time.time()-t0<T:
    G=set()
    for _ in range(random.randint(3,n+2)):
        while 1:
            i=random.randrange(n);j=i+random.randint(1,2*n)
            if (j-i)%n:break
        G.add((i,j))
    lev=closure(G)
    al=lambda i,j:(j//n) in lev[(i,j%n)]
    par=run(n,al,L);N+=1;R+=len(par)
    for i in range(n):
        for j in range(i+1,i+n*(L+2)):
            if (j-i)%n and refl(n,i,j) in par and not al(i,j):
                print("COUNTEREXAMPLE",n,G,(i,j),path(par,refl(n,i,j)),flush=True)
print(n,L,"sets",N,"states",R)
