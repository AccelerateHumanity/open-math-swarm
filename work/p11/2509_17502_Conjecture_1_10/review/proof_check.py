# Independent recount: test every k-subset directly (degrees + connectivity).
from itertools import combinations
from fractions import Fraction as F
import random
def build(nh,classes,t):
    adj=[0]*nh
    for c in classes:
        for _ in range(t):
            v=len(adj); adj.append(0)
            for h in c: adj[v]|=1<<h; adj[h]|=1<<v
    return adj
def ispath(adj,S):
    M=0
    for v in S: M|=1<<v
    ones=0
    for v in S:
        d=(adj[v]&M).bit_count()
        if d==1: ones+=1
        elif d!=2: return False
    if ones!=2: return False
    seen=fr=1<<S[0]
    while fr:
        n=0
        while fr:
            b=fr&-fr; fr^=b; n|=adj[b.bit_length()-1]
        fr=n&M&~seen; seen|=fr
    return seen==M
def count(adj,k): return sum(ispath(adj,S) for S in combinations(range(len(adj)),k))
def cyc(l): return [(i,(i-1)%l) for i in range(l)]
for k,nh,cl,T,g in [(9,5,cyc(5),4,5),(11,6,cyc(6),2,6),(7,4,[(0,),(1,),(0,2),(1,2),(0,3),(1,3)],4,10)]:
    for t in range(1,T+1):
        a=build(nh,cl,t); m=sum(x.bit_count() for x in a)//2; l=(k+1)//2
        conj=4*F(m,k+1)**l; c=count(a,k)
        print(k,t,'m',m,'count',c,'guaranteed',g*t**l,'conj',float(conj),'ratio guaranteed',float(g*t**l/conj)); assert c>=g*t**l>conj
# k=5: per-pair bound, step 1 and step 2, exact integers
random.seed(5); 
for _ in range(1500):
    n=random.randint(5,10); p=random.random(); a=[0]*n
    for i in range(n):
        for j in range(i):
            if random.random()<p: a[i]|=1<<j; a[j]|=1<<i
    s1=0; 
    for i in range(n):
        for j in range(i):
            c=(a[i]&a[j]).bit_count(); x,y=a[i].bit_count(),a[j].bit_count()
            q=c*(x-c)*(y-c); s1+=q; assert (27*q)**2<=16*(x*y)**3
    assert count(a,5)<=s1
print('k=5 ok')
