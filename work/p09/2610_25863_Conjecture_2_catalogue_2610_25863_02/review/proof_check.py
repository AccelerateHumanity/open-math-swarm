# Independent recheck of the construction, directly against the definition.
# Distances come from BFS in C_n, label separation is tested on all pairs at distance <= k
# (pairs further apart carry no condition).
import random
from collections import deque
def bfs(n):
    d=[-1]*n; d[0]=0; q=deque([0])
    while q:
        u=q.popleft()
        for v in ((u+1)%n,(u-1)%n):
            if d[v]<0: d[v]=d[u]+1; q.append(v)
    return d
def data(k,m,n):
    D=k+1; r=D//2; R=D-r; c=(2*r+1)*R-r
    assert c==(D*D+1)//2
    s=(2*r+1)*n//c; Q=(2*r+1)*n-c*s; T=s*R-n
    return D,r,R,c,s,Q,T
def check(k,m,n):
    D,r,R,c,s,Q,T=data(k,m,n)
    assert c*T==r*n-R*Q and T>Q*R*m
    L=lambda x,j:(2*r+1)*(j*R-x)-j*r+((j*R-x)*Q)//T
    f=[]
    for x in range(n):
        j=x//R
        while L(x,j)>=0: j-=1
        while L(x,j)<0: j+=1
        S=[L(x,j+t) for t in range(m)]
        assert len(set(S))==m and min(S)>=0 and max(S)<=c*m
        assert L(x+n,j+s)==L(x,j)
        f.append(S)
    d=bfs(n)
    for x in range(n):
        for t in range(0,min(k,n-1)+1):   # pairs at distance > k carry no condition
            for y in {(x+t)%n,(x-t)%n}:
                assert d[t]==min(t,n-t)
                for a in f[x]:
                    for b in f[y]:
                        if (x,a)!=(y,b): assert abs(a-b)>=k+1-d[(x-y)%n],(k,m,n,x,y,a,b)
    return max(map(max,f))-min(map(min,f))
# Lemma 1 with random non-decreasing h
random.seed(1); N=0
for k in range(1,13):
    D=k+1; r=D//2; R=D-r
    for _ in range(4):
        lo=-40*R; h={}; v=0
        for y in range(lo,-lo+1):
            v+=random.choice([0,0,0,1,random.randint(0,5)]); h[y]=v
        P=[(x,(2*r+1)*(j*R-x)-j*r+h[j*R-x]) for x in range(-12,13) for j in range(-12,13)]
        for a in range(0,len(P)):
            for b in range(a):
                assert abs(P[a][0]-P[b][0])+abs(P[a][1]-P[b][1])>=D; N+=1
print("lemma 1 pairs",N)
cnt=0; eq=0
for k in range(1,8):
    for m in range(1,5):
        D,r,R,c,*_=data(k,m,10)
        n0=c*c*R*(m+1)
        ns=set(range(n0,n0+(2*c if k<=4 else 6)))|{n0+random.randrange(5*n0) for _ in range(3 if k<=5 else 0)}
        for n in ns:
            sp=check(k,m,n); assert sp<=c*m; cnt+=1; eq+=sp==c*m
print("triples with n>=n0 checked",cnt,"span equal to cm in",eq)
# the inequality T>QRm for all n in a long range beyond n0
for k in range(1,21):
    for m in range(1,9):
        D,r,R,c,*_=data(k,m,10); n0=c*c*R*(m+1)
        for n in range(n0,n0+2*c+5):
            D,r,R,c,s,Q,T=data(k,m,n); assert T>Q*R*m
print("inequality ok")
