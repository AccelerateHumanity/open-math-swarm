# pointwise test: insertion model; removing minimal y vs keeping it
import itertools,sys
from collections import Counter
def posets(n):
    def rec(i,dn):
        if i==n: yield tuple(dn);return
        for d in range(1<<i):
            if all(not(d>>j&1) or dn[j]&~d==0 for j in range(i)): yield from rec(i+1,dn+[d])
    yield from rec(0,[])
def ins(a,c,dn):
    r=[]
    for v in reversed(a):
        if dn[c]>>v&1: r.append(c); c=v
        else: r.append(v)
    r.append(c); return r[::-1]
def prom(a,dn):
    a=list(a)
    for i in range(len(a)-1):
        if not dn[a[i+1]]>>a[i]&1:a[i],a[i+1]=a[i+1],a[i]
    return a
n=int(sys.argv[1]); C=Counter(); ex={}
for dn in posets(n):
    for y in range(n):
        if dn[y]: continue
        rest=[i for i in range(n) if i!=y]
        for e in itertools.permutations(rest):
            a=[]
            for c in e:a=ins(a,c,dn)
            zq=a[0]
            if n<=4:
                p=list(e)
                for _ in range(n-2):p=prom(p,dn)
                assert p[0]==zq
            for k in range(n-1):
                b=[]
                for c in e[:k]+(y,)+e[k:]: b=ins(b,c,dn)
                gen= b[0]==zq or dn[zq]>>b[0]&1
                cond = not(dn[zq]==1<<y) or b[0]==y
                C['gen',gen]+=1;C['cond',cond]+=1
                if not gen: ex.setdefault('gen',(dn,y,e,k,a,b))
                if not cond: ex.setdefault('cond',(dn,y,e,k,a,b))
print(n,C,ex)
