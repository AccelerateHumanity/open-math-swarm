import random,sys
from itertools import combinations
from math import comb
from collections import Counter
from matroid_test import cliques
n,r,m,P,trials=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),sys.argv[4],int(sys.argv[5])
S=list(combinations(range(n),r));idx={s:i for i,s in enumerate(S)}
cl=[[idx[e] for e in C] for C in cliques(n,r,m,P)]
inc=[[] for _ in S]
for k,C in enumerate(cl):
    for e in C:inc[e].append(k)
c=r*(m-1); B=comb(n-1,r-1)-comb(max(n-1-c,0),r-1)
st=Counter();shown=0
for t in range(trials):
    o=list(range(len(S)));random.shuffle(o)
    if t%3:
        w=[random.random() for _ in range(n)];z=random.choice([.1,.5,1,2]);o.sort(key=lambda i:sum(w[x] for x in S[i])+random.random()*z)
    cnt=[0]*len(cl);G=set()
    for e in o:
        if all(cnt[k]<m-1 for k in inc[e]):
            G.add(S[e])
            for k in inc[e]:cnt[k]+=1
    L=[]
    for i in range(n):
        j=(i+1)%n;l=0
        for e in G:
            if i in e:
                if j in e:l+=1
                elif tuple(sorted(set(e)-{i}|{j})) in G:l+=1
        L.append(l)
    st[(len(G),min(L[:-1])-B)]+=1
    if min(L[:-1])>B and shown<2:shown+=1;print(sorted(G) if r==2 else len(G),L,B)
print(n,r,m,P,"ex",comb(n,r)-comb(max(n-c,0),r),"B",B,sorted(st.items()))
