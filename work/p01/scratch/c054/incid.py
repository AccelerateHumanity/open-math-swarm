# incidence-algebra proof check: series F(t) from chains of ideals = brute lattice counts, and duality, as power series mod t^(M+1)
import itertools, random
M=8
def mul(a,b):
    c=[0]*(M+1)
    for i,x in enumerate(a):
        if x:
            for j in range(M+1-i): c[i+j]+=x*b[j]
    return c
def series(R,d):
    dn=[sum(1<<i for i in range(d) if (i,j) in R) for j in range(d)]; up=[sum(1<<j for j in range(d) if (i,j) in R) for i in range(d)]
    ids=sorted((I for I in range(1<<d) if all(dn[j]&~I==0 for j in range(d) if I>>j&1)),key=lambda I:bin(I).count('1'))
    one=[1]+[0]*M; c=[0]+[1]*M; u=[1]*(M+1)
    def f(I,J):
        D=J&~I; r=one
        seen=0
        for i in range(d):
            if D>>i&1 and not seen>>i&1:
                cl=up[i]&dn[i]; seen|=cl
                if up[i]&D==cl: k=bin(cl).count('1'); r=mul(r,[1 if e==0 else -1 if e==k else 0 for e in range(M+1)])
        return r
    N={}
    for J in ids:
        s=one[:] if J==0 else [0]*(M+1)
        for I in ids:
            if I!=J and I&~J==0: s=[a+b for a,b in zip(s,mul(mul(N[I],c),f(I,J)))]
        N[J]=s
    t=[sum(x) for x in zip(*N.values())]
    for _ in range(d): t=mul(t,u)
    return t
def gauge(R,d,x):
    y=[max([0]+[x[j] for j in range(d) if (i,j) in R]) for i in range(d)]; return max(y)+sum(y)-sum(x)
def brute(R,d,m):
    c=[0]*(m+1)
    for x in itertools.product(range(-m,m+1),repeat=d):
        g=gauge(R,d,x)
        if g<=m:c[g]+=1
    return c
random.seed(0); bad=0
for it in range(600):
    d=random.randint(1,7); R={(i,i) for i in range(d)}|{(i,j) for i in range(d) for j in range(d) if random.random()<.8/d}
    while True:
        S=R|{(i,l) for (i,j) in R for (k,l) in R if j==k}
        if S==R:break
        R=S
    F=series(R,d); bad+= F!=series({(j,i) for i,j in R},d)
    if d<=4: bad+= F[:4]!=brute(R,d,3)
print("bad",bad)
