import sys,math
rows=[tuple(map(int,l.split())) for l in open(sys.argv[1])]; s=math.sqrt(2); N=len(rows)-1
ww=sorted((p,r) for r,d,p in rows if p and p<=0.55*N*1.4)
lo=hi=None
def rng(seq,name):
    k=64; a=1e9;b=-1e9
    for i,x in enumerate(seq,1):
        a=min(a,x);b=max(b,x)
        if i==k or i==len(seq): print(name,i,round(a,3),round(b,3)); k*=2
rng([p-(1+s)*n for n,(p,r) in enumerate(ww,1)],'w'); rng([r-(1+s/2)*n for n,(p,r) in enumerate(ww,1)],'t')
rng([d-(1+s/2)*r for r,d,p in rows if r],'diag')
rng([p-s*r for p,r in ww],'w-s*t')
