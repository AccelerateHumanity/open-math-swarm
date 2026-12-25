# exact optimum with structure; prints the best tree with a heavy branch at the centre and the best overall (even d)
import sys
from functools import lru_cache
NEG=-10**18
def solve(n,h0):
    g=lambda s:s*(n-s)
    # ex[h][m] best rooted tree exact height h size m, all leaves at depth h (Theorem 3.8)
    ex=[[NEG]*(n+1) for _ in range(h0)]; ch=[dict() for _ in range(h0)]
    ex[0][1]=0
    F=None
    for h in range(h0):
        F=[NEG]*(n); F[0]=0; c=[0]*n
        for m in range(1,n):
            for s in range(1,m+1):
                if ex[h][s]>=0 and F[m-s]>=0:
                    v=F[m-s]+ex[h][s]+g(s)
                    if v>F[m]: F[m]=v;c[m]=s
        if h+1<h0:
            for m in range(1,n): ex[h+1][m+1]=F[m]
            ch[h+1]={m+1:c for m in range(1,n)}
        top=c
    def st(h,s):
        # describe: compress path
        k=0
        while h>0:
            kids=[];m=s-1;c=ch[h][s]
            while m: kids.append(c[m]);m-=c[m]
            if len(kids)>1: 
                from collections import Counter
                return "P%d[%s]"%(k,",".join("%dx%s"%(q,st(h-1,z)) for z,q in sorted(Counter(kids).items())))
            k+=1;h-=1;s=kids[0]
        return "P%d"%k
    f=[ex[h0-1][s]+g(s) if ex[h0-1][s]>=0 else NEG for s in range(n)]
    two=[(f[s]+f[n-1-s],s) for s in range(1,n-1)]
    hv=max(x for x in two if 2*x[1]>n)
    ba=max(x for x in two if 2*x[1]<=n and 2*(n-1-x[1])<=n) if any(2*x[1]<=n and 2*(n-1-x[1])<=n for x in two) else None
    print("n",n,"d",2*h0,"d/n %.3f"%(2*h0/n),"overall",F[n-1])
    print("  heavy2",hv[0]-F[n-1],hv[1],st(h0-1,hv[1]),"|",n-1-hv[1],st(h0-1,n-1-hv[1]))
    if ba:print("  bal2",ba[0]-F[n-1],ba[1],st(h0-1,ba[1]),"|",st(h0-1,n-1-ba[1]))
    m=n-1;r=[]
    while m:r.append((top[m],st(h0-1,top[m])));m-=top[m]
    print("  best",r)
n=int(sys.argv[1])
for d in map(int,sys.argv[2:]): solve(n,d//2)
