from math import log,lgamma,floor
def ok(N,r,g,f):
    eta=3-r
    # smallest k: ln r + ln C(N,k) - C(k,2) ln r + k ln(1+g) <0
    k=2
    while log(r)+(lgamma(N+1)-lgamma(k+1)-lgamma(N-k+1) if N<1e6 else k*log(N)-lgamma(k+1))-k*(k-1)/2*log(r)+k*log(1+g)>=0:k+=1
    M=N;D=1  # Alice's first edge
    for i in range(k):   # k stages give k+1 builder vertices
        if M-2-D<=0:return None
        T=(1+1/g)*M/eta+1
        B=((r-1)*(M-2-D)-M/g)/r
        t=floor(2*T/(f*M))
        M=floor(B-2*T/(t+1));D+=t
        if M<1:return None
    return k
best=None
for e in range(6,80):
    N=10**(e/2)
    for r in [2.1,2.2,2.3,2.4,2.5,2.6,2.7,2.8,2.9]:
        for g in [3,10,30,100,1000]:
            for f in [.005,.01,.02,.04,.08,.15]:
                k=ok(N,r,g,f)
                if k: print("N=1e%.1f"%(e/2),r,g,f,"k=",k);raise SystemExit
