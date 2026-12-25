"""Check the individual lemmas of solution.lean, 0-based as there. Exhaustive n<=8 (pairs), n<=10 (separate),
random n=12,14. Uses only the definitions rk, kk, ee."""
import random, itertools
random.seed(1)
def pms(v):
    if not v: yield {}; return
    a=v[0]
    for b in v[1:]:
        for r in pms([x for x in v[1:] if x!=b]): yield {**r,a:b,b:a}
def rnd(n):
    v=list(range(n)); random.shuffle(v); m={}
    for t in range(0,n,2): m[v[t]]=v[t+1]; m[v[t+1]]=v[t]
    return tuple(m[x] for x in range(n))
rk=lambda m,i,j: sum(m[x]<j for x in range(i))
kk=lambda m,i,j: sum(m[x]<i for x in range(j,len(m)))
ee=lambda m,i,j: sum(m[x]<j for x in range(i,j))
cnt=dict.fromkeys(("separate","odd","ranks_cases","step","rk_sw","overlap"),0)
def separate(m,i,ip,j):
    n=len(m); G=[set() for _ in range(n)]
    def add(x,y): assert x!=y; G[x].add(y); G[y].add(x)
    for x in range(ip):
        for y in range(j):
            if x!=y: add(x,y)
    for x in range(i):
        for c in range(j,n):
            if not (x==i-1 and m[c]>=i): add(x,c)
    W=[b for b in range(ip,j) if m[b]<ip]; assert len(W)%2==0; random.shuffle(W)
    for t in range(0,len(W),2): add(W[t],W[t+1])
    for x in range(n): add(x,m[x])
    d=[len(g) for g in G]; k=kk(m,i,j)
    assert d==[n-1]*(i-1)+[j-1+k]+[j-1]*(ip-i)+[ip+1]*(j-ip)+[i]*(n-j)
    assert all(d[t]>=d[t+1] for t in range(n-1)) and d[-1]>=1
    # tight count: any H with these degrees has  sum_{x>=j} #{y>=i adjacent} <= #{x>=j : m x>=i}
    assert sum(d[:i])-sum(d[j:])==i*(j-1)-((n-j)-k)
    cnt["separate"]+=1; cnt["odd"]+=ip>i
def sep_all(m):
    n=len(m)
    for j in range(1,n+1):
        for i in range(1,j+1):
            if kk(m,i,j)<1: continue
            if ee(m,i,j)%2==0: separate(m,i,i,j)
            if i+3<=j and m[i]<j and ee(m,i+1,j)%2==0: separate(m,i,i+1,j)
def ranks_case(m,v):
    """smallest j-i violation: conclusion needed to apply `separate`"""
    n=len(m)
    for g in range(n+1):
        for i in range(0,n+1-g):
            j=i+g
            if kk(v,i,j)<kk(m,i,j):
                assert i>=1
                if ee(m,i,j)%2: assert i+3<=j and m[i]<j and ee(m,i+1,j)%2==0; cnt["ranks_cases"]+=1
                return False
    return True
def step(m,v):
    n=len(m); a=min(x for x in range(n) if m[x]!=v[x]); p=m[a]; q=v[a]
    assert a<p<q
    b=min(x for x in range(a+1,n) if p<m[x]<=q); c=m[b]
    w=list(m); w[a]=c; w[b]=p; w[p]=b; w[c]=a; w=tuple(w)
    assert len({a,b,p,c})==4 and all(w[w[x]]==x!=w[x] for x in range(n))
    for i in range(n+1):
        for j in range(n+1):
            t1=a<i<=b and p<j<=c; t2=p<i<=c and a<j<=b
            assert rk(m,i,j)==rk(w,i,j)+t1+t2; assert rk(v,i,j)<=rk(w,i,j)
            cnt["rk_sw"]+=1; cnt["overlap"]+=t1 and t2
    cnt["step"]+=1; return w
for n in (2,4,6,8,10):
    P=[tuple(d[x] for x in range(n)) for d in pms(list(range(n)))]
    for m in P: sep_all(m)
    if n<=8:
        for m in P:
            for v in P:
                if ranks_case(m,v) and m!=v: step(m,v)
    print(n,cnt,flush=True)
for n in (12,14):
    for _ in range(300): sep_all(rnd(n))
    for _ in range(1500):
        v,m=rnd(n),rnd(n); ranks_case(m,v)
        # comparable pairs: climb from v by reverse switches, then descend with the proof's step
        m=v
        for _ in range(random.randrange(1,12)):
            a,b=random.sample(range(n),2)
            if a<b and m[a]>m[b] and len({a,b,m[a],m[b]})==4:
                w=list(m);A,B=m[a],m[b];w[a]=B;w[B]=a;w[b]=A;w[A]=b;m=tuple(w)
        while m!=v: assert ranks_case(m,v); m=step(m,v)
    print(n,cnt,flush=True)
