# Conjecture 8.2 of 2607.16690: multiplicity of largest odd part = r_pi
from sympy.utilities.iterables import partitions
def phi(l):
    c=dict(l); s=[]
    while c:
        ks=sorted((k for k in c if c[k]),reverse=True); i=0; bl=0; d=dict(c)
        while i<len(ks):
            t=ks[i]; bl+=1 if t==1 else 2
            d[t]-=1
            if t>1: d[t-2]=d.get(t-2,0)+1
            i+=2 if (i+1<len(ks) and ks[i+1]==t-2 and t>1) else 1
        c={k:v for k,v in d.items() if v}; s.append(bl)
    return [sum(x>=i for x in s) for i in range(1,s[0]+1)]
bad={}
tot=0
for n in range(1,46):
    odd=[{}]
    def gen(rem,mx):
        if rem==0: yield {}; return
        for t in range(min(mx,rem)-(1-min(mx,rem)%2),0,-2):
            for a in range(1,rem//t+1):
                for r in gen(rem-a*t,t-2):
                    yield {t:a,**r}
    for l in gen(n,n):
        pi=phi(l); p=pi+[0]; N=max(l); r=l[N]; tot+=1
        cand=[(j+ -(-p[j]//(p[j]-p[j+1])),j) for j in range(len(pi))]
        M=max(cand)[0]; J=[j for v,j in cand if v==M]
        assert M==(N+1)//2 , (l,pi)
        rs=[((p[j]-1)%(p[j]-p[j+1]))+1 for j in J]
        for name,ok in (('first',rs[0]==r),('last',rs[-1]==r),('any',r in rs),('max',max(rs)==r),('min',min(rs)==r)):
            if not ok and name not in bad: bad[name]=(n,l,pi,J,rs,r)
print(tot,bad)
