# orbits of cyclic groups C_N with characters: scan d(K,simplex)-n
import sys,itertools,math;from dt import *
n=int(sys.argv[1]);lo,hi=int(sys.argv[2]),int(sys.argv[3]);st=int(sys.argv[4])
def body(N,ch):
    k=np.arange(N)
    cols=[]
    for a in ch:
        cols.append(np.cos(2*np.pi*a*k/N))
        if 2*a!=N:cols.append(np.sin(2*np.pi*a*k/N))
    return np.array(cols).T
res=[]
for N in range(max(lo,n+2),hi+1):
    seen=set()
    m=n//2
    opts=[c for c in itertools.combinations(range(1,(N-1)//2+1),m)]
    for c in opts:
        if n%2:
            if N%2:continue
            c=c+(N//2,)
        if math.gcd(N,*c)!=1:continue
        key=min(tuple(sorted(min(u*a%N,-u*a%N) for a in c)) for u in range(1,N) if math.gcd(u,N)==1)
        if key in seen:continue
        seen.add(key)
        try:b=d(body(N,c),st)
        except Exception as e:continue
        res.append((b,N,c))
        if b>n+1e-4:print(n,N,c,round(b,6),flush=True)
res.sort(reverse=True);print('top',res[:5])
