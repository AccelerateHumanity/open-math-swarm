import itertools,random,time,sys
def add(a,b):
    n=max(len(a),len(b));return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(n)]
def mul(a,b):
    B=max(sum(a)*sum(b),1).bit_length()+1
    f=lambda p:sum(x<<(B*i) for i,x in enumerate(p))
    z=f(a)*f(b);m=(1<<B)-1;o=[]
    for _ in range(len(a)+len(b)-1):o.append(z&m);z>>=B
    return o
def D(word):
    A=[0,1];C=[1]
    for ch in word:
        if ch=='L': A=[0]+add(A,C)
        else: C=add(A,C);A=[0]+A
    n=len(word)+1
    A+= [0]*(n+1-len(A)); C+=[0]*(n+1-len(C))
    P=mul(A[::-1],C);Q=mul(A,C[::-1])
    return (sum(A),sum(C)),[P[i]-Q[i] for i in range(n)]
print(D(''),D('L'),D('LL'),D('RLL'))
bad=c=0;t=time.time();mr=9
def chk(w):
    global bad,c,mr
    ab,d=D(w);c+=1
    assert min(d)>0,(w,d)
    for i in range(1,len(d)-1):
        r=d[i]**2/(d[i-1]*d[i+1])
        if r<mr: mr=r;print("min ratio",r,ab,i,len(d),w,flush=True)
        if d[i]**2<d[i-1]*d[i+1]: bad+=1; print("CEX",w,ab,d);raise SystemExit
for n in range(1,14):
    for w in itertools.product('LR',repeat=n-1): chk('L'+''.join(w))
print("exh",c,time.time()-t)
random.seed(2)
while time.time()-t<150:
    n=random.randint(10,70);p=random.choice([.5,.1,.2,.03]);w='L'
    for _ in range(n): w+= (w[-1] if random.random()>p else 'LR'[w[-1]=='L'])
    chk(w)
print("total",c,"bad",bad)
