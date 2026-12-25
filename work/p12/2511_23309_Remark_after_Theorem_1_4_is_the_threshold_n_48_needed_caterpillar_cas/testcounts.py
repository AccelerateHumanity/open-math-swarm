# Test of the closed counts of batons and tritons (used in batons/tritons/local/brute) against direct subgraph enumeration.
import random, networkx as nx
from math import comb
from itertools import combinations
from collections import Counter
random.seed(5)
def build(e):
    G=nx.path_graph(len(e)); k=len(e)
    for i,x in enumerate(e):
        for _ in range(x+(1 if i in(0,len(e)-1) else 0)+(1 if len(e)==1 else 0)): G.add_edge(i,k); k+=1
    return G
def enc(T,v,p): return "("+"".join(sorted(enc(T,w,v) for w in T[v] if w!=p))+")"
key=lambda T:min(enc(T,c,None) for c in nx.center(T))
def triton(j,k,a,b,c):
    e=[0]*(j+k+1); e[0]=a-2; e[j]=b-2; e[j+k]=c-2; return build(e)
C=lambda n,k: comb(n,k) if n>=0 else 0
tests=0
for it in range(12):
    r=random.randint(4,7); e=[0]*r
    for _ in range(random.randint(3,6)): e[random.randrange(r)]+=1
    G=build(e); n=len(G); cnt={}
    for m in range(4,min(n,10)+1):
        c=Counter()
        for s in combinations(range(n),m):
            H=G.subgraph(s)
            if H.number_of_edges()==m-1 and nx.is_connected(H): c[key(H)]+=1
        cnt[m]=c
    for j in range(1,r):
        for a in range(2,5):
            for b in range(2,5):
                B=build([a-2]+[0]*(j-1)+[b-2]); 
                if len(B) not in cnt: continue
                f=sum(C(e[i]+1,a-1)*C(e[i+j]+1,b-1)+(a!=b)*C(e[i]+1,b-1)*C(e[i+j]+1,a-1) for i in range(r-j))
                assert f==cnt[len(B)][key(B)]; tests+=1
        for k in range(1,r-j):
            for a in range(2,5):
                for b in range(3,5):
                    for c in range(2,5):
                        B=triton(j,k,a,b,c)
                        if len(B) not in cnt: continue
                        g=lambda x,y,z:C(x+1,a-1)*C(y,b-2)*C(z+1,c-1)
                        f=0
                        for i in range(r-j-k): f+=g(e[i],e[i+j],e[i+j+k])+g(e[i+j+k],e[i+k],e[i])
                        if j==k and a==c: assert f%2==0; f//=2
                        assert f==cnt[len(B)][key(B)]; tests+=1
print("count formulas agree with direct enumeration in",tests,"tests")
