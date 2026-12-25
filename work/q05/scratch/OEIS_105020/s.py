from math import isqrt
def a(n):
    c=(isqrt(8*n+1)-1)//2
    k=n-c*(c+1)//2
    i=c-k
    return (c+1)**2-i*i
def semi(v):
    if v<4: return False
    cnt=0;p=2
    while p*p<=v:
        while v%p==0: v//=p;cnt+=1
        if cnt>2: return False
        p+=1
    if v>1: cnt+=1
    return cnt==2
cnt=0
for n in range(1,20000):
    v=2*n+1
    for d in range(1,isqrt(v)+1):
        if v%d: continue
        e=v//d; c=(d+e)//2-1; ip=(e-d)//2
        i=c*(c+1)//2+c-ip
        assert a(i)==v
        j=i+n+1
        if a(j)==2*n+3:
            canon=(i==n*(n+1)//2)
            if not canon:
                ok=any(semi(a(k)) for k in range(i+1,j))
                print(n,i,j,d,e,ok)
            cnt+=1
print("pairs",cnt)
