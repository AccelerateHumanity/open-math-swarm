# 2606.14877 Conj 2.6 and 8.2 brute force, all diagonal multisets
import itertools,sys
from collections import defaultdict
def area(n):
    def rec(a):
        if len(a)==n: yield tuple(a); return
        for v in range(a[-1]+2): yield from rec(a+[v])
    yield from rec([0])
for n,M in ((2,3),(3,4),(4,4),(5,3),(5,4),(6,3)):
    C={}
    for a in area(n):
        m=tuple(sorted(a))
        for w in itertools.product(range(1,M+1),repeat=n):
            if any(a[j+1]==a[j]+1 and w[j]>=w[j+1] for j in range(n-1)): continue
            val=[j for j in range(1,n) if a[j-1]>a[j] or (a[j-1]==a[j] and w[j-1]<w[j])]
            em=[sum(1 for j in range(i+1,n) if (a[i]==a[j] and w[i]<w[j]) or (a[i]==a[j]+1 and w[i]>w[j])) for i in range(n)]
            T=sum(em)
            for k in range(len(val)+1):
                for S in itertools.combinations(val,k):
                    d=T-sum(em[i] for i in S)-k
                    for r in range(1,M):
                        Xi=[];g=[];gap=0;u=v=0
                        for i in range(n):
                            if w[i] in (r,r+1):
                                if w[i]==r:u+=1
                                else:v+=1
                                if i not in S: g.append((gap,a[i]))
                            else: Xi.append((a[i],w[i],i in S)); gap+=1
                        key=(m,k,r,tuple(Xi))
                        D=C.setdefault(key,{}).setdefault(tuple(sorted(g)),defaultdict(int))
                        D[(d,u,v)]+=1
    sym=lambda D: all(D.get((d,v,u),0)==c for (d,u,v),c in D.items())
    badr=badc=nr=0;exr=exc=None; ar=defaultdict(int)
    for key,G in C.items():
        tot=defaultdict(int)
        for g,D in G.items():
            nr+=1
            if not sym(D):
                badr+=1; ar[sum(key[0])]+=1
                if exr is None: exr=(key,g,dict(D))
            for x,c in D.items(): tot[x]+=c
        if not sym(tot):
            badc+=1
            if exc is None: exc=(key,dict(tot))
    print(n,M,"coarse",len(C),"bad",badc,exc,"| refined",nr,"bad",badr,dict(ar),exr,flush=True)
