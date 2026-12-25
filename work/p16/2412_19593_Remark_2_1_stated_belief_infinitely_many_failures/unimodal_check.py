import sys,math
from itertools import permutations
P=[2305843009213693951,2305843009213693921]; inv=pow(P[0],-1,P[1]); L2=P[0]*P[1]
bad=[]
for line in sys.stdin:
    f=line.split(); m=int(f[0]); a=[]
    for t in f[1:]:
        x,y=map(int,t.split(',')); a.append(x+P[0]*(((y-x)*inv)%P[1]))
    assert math.factorial(m)<L2 and sum(a)==math.factorial(m) and a==a[::-1] and len(a)-1==m*m//4
    if m<=8:
        b=[0]*len(a)
        for w in permutations(range(m)): b[sum(w[i]>w[j] for i in range(m) for j in range(i+1,m,2))]+=1
        assert a==b
    n=len(a)-1; d=[k for k in range((n+1)//2) if a[k]>a[k+1]]
    lc=[k for k in range(1,n) if a[k]**2<a[k-1]*a[k+1]]
    if d: bad.append(m)
    print(m,"unimodal" if not d else "NOT unimodal at %s"%d,"| log-concavity failures:",len(lc),"| P(-1)/m! = %.3g"%(sum((-1)**i*x for i,x in enumerate(a))/math.factorial(m)))
print("non-unimodal m:",bad)
