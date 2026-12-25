# Same checks on the long orbits of record seeds, plus the square/cube translation step (case c = a = 2).
import runpy,sys
def cn(w):
    N=len(w);best=1;bp=N
    for p in range(1,N//2+1):
        if (best+1)*p>N: break
        r=0
        while N-1-r-p>=0 and w[N-1-r]==w[N-1-r-p]: r+=1
        if r//p+1>best: best=r//p+1;bp=p
    return best,bp      # bp = least root length of a best-th power
def A(a,L):
    w=[]
    while len(w)<L: w.append(max(a,cn(w)[0] if w else 0))
    return w
P={a:A(a,400) for a in (3,4)}
s48="223223232223222322322232232322232223223222322323"
base=["22322322323222323223223",s48,"2322322323222323223223"]
def orbit(s):
    x=[int(c) for c in s];n=len(x);L={}
    while True:
        c,p=cn(x)
        L[len(x)]=(c,c*p)
        x.append(c)
        if c==1: return n,x,L
seeds=list(base)
n,x,_=orbit(s48);print("48-seed total before the 1:",len(x)-1)
seeds.append("".join(map(str,x[:-1]))+s48)
for s in seeds:
    n,x,L=orbit(s);print("seed",n,"total",len(x)-1)
    y=[None]+x;ex=sq=0
    for e in range(n+1,len(x)+1):
        if e<len(x): assert y[e+1]<=y[e]+1
        if y[e]<3:
            t=0
            while e+t+1<=len(x) and y[e+t+1]>=3:t+=1
            assert y[e+1:e+1+t]==P[3][:t]; ex+=t>0
    for m,(c,l) in L.items():
        if c==2:
            p=l//2;f=m-p
            if f>=n and L[f][0]>=2:
                assert L[f][1]>p   # least power at the end of the first copy starts strictly before the square
                sq+=1
    print(" excursions",ex,"minimal squares tested",sq)
