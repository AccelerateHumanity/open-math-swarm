import random
# independent checks. cn via direct period scan: returns (curl, length of shortest curl-th power)
def cn(x):
    L=len(x);best=1;bl=1;p=1
    while p*(best+1)<=L:
        # matched run for period p
        j=L-1;need=0
        while j-p>=0 and x[j]==x[j-p]: j-=1
        k=(L-1-j)//p+1
        if k>best: best=k;bl=k*p
        p+=1
    return best,bl
def brute(x):
    L=len(x);b=1;bl=1
    for p in range(1,L+1):
        k=1
        while (k+1)*p<=L and x[L-(k+1)*p:L-k*p]==x[L-p:]:k+=1
        if k>b:b=k;bl=k*p
    return b,bl
random.seed(12345)
for _ in range(20000):
    w=[random.choice([2,3]) for _ in range(random.randint(1,30))]
    assert cn(w)==brute(w)
def A(m,L,stop=None):
    x=[m]
    while len(x)<L:
        x.append(max(m,cn(x)[0]))
        if x[-1]==stop:break
    return x
print("A2 first 4",len(A(2,3000,4)),"A3 first 5",len(A(3,3000,5)),"A4 first 6",len(A(4,6000,6)))
As={a:A(a,1500) for a in range(2,8)}
def orbit(seed,cap=2000):
    x=list(seed)
    while len(x)<cap:
        c=cn(x)[0]
        if c==1:break
        x.append(c)
    return x
ex=up=caseA=0;mx=0
for t in range(60000):
    n=random.randint(1,40);b=random.choice([3,3,4,5,6]);mode=random.random()
    if mode<.5: s=[random.randint(2,b) for _ in range(n)]
    else:
        w=[random.randint(-1,b) for _ in range(random.randint(1,8))]; s=(w*20)[:n]
        if random.random()<.5:s[random.randrange(n)]=random.randint(1,b)
    x=orbit(s);mx=max(mx,len(x)-n)
    # 0-index i = position i+1; tail indices >=n
    for i in range(n,len(x)):
        if i+1<len(x): assert x[i] in s  # last letter before a 1 may be new
        if i+1<len(x): assert x[i+1]<=x[i]+1
        up+=1
    for a in range(2,8):
        for e in range(n,len(x)):
            if x[e]<a:
                j=e+1
                while j<len(x) and x[j]>=a:
                    assert x[j]==As[a][j-e-1];j+=1
                ex+=j>e+1
    # case c=a: window from s1 on, purely as implication
    r={};c={}
    for m in range(n,len(x)):
        cc,l=cn(x[:m]);c[m]=cc;r[m]=m-l+1
    for m in c:
        a=c[m];p=(m-r[m]+1)//a;f=r[m]+p-1
        if f in c and c[f]>=a:
            caseA+=1; assert r[f]<r[m],(s,m)
print("orbits ok; tail",up,"excursions",ex,"caseA",caseA,"longest tail",mx)
# overlap lemma: build minimal words satisfying ONLY hypotheses, union-find: check period q forced
cnt=0
for c in range(2,6):
  for q in range(1,13):
    for q2 in range(2*q,3*q+6):
      for R in range(1,q+1):
        n=c*q2;P=list(range(n))
        def F(i):
            while P[i]!=i:P[i]=P[P[i]];i=P[i]
            return i
        def U(i,j):P[F(i)]=F(j)
        for i in range(n-q2):U(i,i+q2)
        for i in range(c*q-q):U(i,i+q)
        for i in range(R):U(q-1-i,q2-1-i)
        lo=q2-R;hi=q2+c*q-1
        assert hi<n
        for t in range(lo,hi-q+1):assert F(t)==F(t+q)
        assert hi-lo+1==c*q+R
        cnt+=1
print("overlap lemma param sets",cnt)
