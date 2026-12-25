import itertools,random
# independent check of covering lemma and of part 3 by brute group multiplication
def cover(p,m):
    fs=[(1,)+(0,)*(m-1)]
    for i in range(m-1):
        for c in range(1,p):
            v=[1]+[0]*(m-1); v[1+i]=-c; fs.append(tuple(v))
    assert len(set(fs))==(m-1)*(p-1)+1
    for v in itertools.product(range(p),repeat=m):
        if all(sum(a*b for a,b in zip(f,v))%p for f in fs): assert not any(v[1:]) and v[0]
for a in [(2,3),(2,5),(3,3),(3,5),(5,3),(5,4),(7,3)]: cover(*a)
def act(t,a,p,r):           # apply prod e_i^{t_i}, e_i=1+X_i, one step at a time
    a=list(a)
    for i in range(r):
        for _ in range(t[i]):
            b=a[:]
            for s in range(1<<r):
                if s>>i&1: b[s]=(b[s]+a[s^(1<<i)])%p
            a=b
    return a
def mul(x,y,p,r):
    (a,t),(b,u)=x,y; c=act(t,b,p,r)
    return (tuple((i+j)%p for i,j in zip(a,c)),tuple((i+j)%p for i,j in zip(t,u)))
def chk(p,x):
    r=p-1;y=x
    for _ in range(p-1): y=mul(y,x,p,r)
    k=-x[0][0]
    for t in x[1]: k=k*t
    assert y==((0,)*((1<<r)-1)+(k%p,),(0,)*r),(x,y)
for p in (2,3):
    r=p-1
    for a in itertools.product(range(p),repeat=1<<r):
        for t in itertools.product(range(p),repeat=r): chk(p,(a,t))
random.seed(5)
for p,n in ((5,20000),(7,1500)):
    r=p-1
    R=lambda:(tuple(random.randrange(p) for _ in range(1<<r)),tuple(random.randrange(p) for _ in range(r)))
    for _ in range(n):
        x,y,z=R(),R(),R(); chk(p,x)
        if _<300: assert mul(mul(x,y,p,r),z,p,r)==mul(x,mul(y,z,p,r),p,r)
print("ok")
