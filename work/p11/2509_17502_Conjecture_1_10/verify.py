# Exact counts of induced P_k in the families of the write-up, and a random test of the k=5 inequality.
import random, math
from itertools import combinations
def count_paths(adj,k):
    n=len(adj); tot=0
    def ext(last,forb,length):
        nonlocal tot
        if length==k: tot+=1; return
        c=adj[last]&~forb
        while c:
            b=c&-c; c^=b; v=b.bit_length()-1
            ext(v,forb|adj[last]|b,length+1)
    for v in range(n): ext(v,1<<v,1)
    assert tot%2==0
    return tot//2
def hubs(n,sets,t):  # n hubs; each S in sets gives t vertices with neighbourhood S
    N=n+t*len(sets); adj=[0]*N; v=n; m=0
    for S in sets:
        for _ in range(t):
            for h in S: adj[v]|=1<<h; adj[h]|=1<<v; m+=1
            v+=1
    return adj,m
for t in (1,2,3,4):
    a,m=hubs(4,[(0,),(1,),(0,2),(2,1),(0,3),(3,1)],t); c=count_paths(a,7)
    print("k=7 t",t,"m",m,"count",c,">= 10t^4 =",10*t**4,"conjectured",4*(m/8)**4); assert m==10*t and c>=10*t**4
for k in (9,11):
    l=(k+1)//2
    for t in (1,2,3) if k==9 else (1,2):
        a,m=hubs(l,[(i,(i+1)%l) for i in range(l)],t); c=count_paths(a,k)
        print("k",k,"t",t,"m",m,"count",c,">=",l*t**l,"conjectured",4*(m/(k+1))**l); assert c>=l*t**l
random.seed(1)
for _ in range(3000):
    n=random.randint(5,11); p=random.random(); adj=[0]*n
    for i,j in combinations(range(n),2):
        if random.random()<p: adj[i]|=1<<j; adj[j]|=1<<i
    d=[bin(x).count('1') for x in adj]
    s1=0
    for i,j in combinations(range(n),2):
        c=bin(adj[i]&adj[j]).count('1'); s1+=c*(d[i]-c)*(d[j]-c)
    s2=sum((d[i]*d[j])**1.5 for i,j in combinations(range(n),2))*4/27
    D=sum(d); c5=count_paths(adj,5)
    assert c5<=s1<=s2+1e-9<=D**3/54+1e-6
print("k=5 inequalities hold on 3000 random graphs")
