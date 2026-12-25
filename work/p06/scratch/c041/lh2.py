# random large tests of Conjecture 8.2 (lecture hall position = max r among tight j)
import random
def phi(c):
    s=[]
    while c:
        ks=sorted(c,reverse=True); i=0; bl=0; d=dict(c)
        while i<len(ks):
            t=ks[i]; bl+=1 if t==1 else 2; d[t]-=1
            if t>1: d[t-2]=d.get(t-2,0)+1
            i+=2 if (i+1<len(ks) and ks[i+1]==t-2) else 1
        c={k:v for k,v in d.items() if v}; s.append(bl)
    return [sum(x>=i for x in s) for i in range(1,s[0]+1)]
random.seed(5); bad=0
for T in range(20000):
    k=random.randint(1,9); W=random.choice([5,12,25]); l={2*random.randint(0,W)+1:random.randint(1,random.choice([2,6,20])) for _ in range(k)}
    pi=phi(l); p=pi+[0]; N=max(l)
    v=[(j+ -(-p[j]//(p[j]-p[j+1])),((p[j]-1)%(p[j]-p[j+1]))+1) for j in range(len(pi))]
    if max(v)!=((N+1)//2,l[N]): bad+=1; print(l,pi,v)
print('bad',bad)
