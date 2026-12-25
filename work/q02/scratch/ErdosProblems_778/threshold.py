# Certifies: for every k in [k0,300], Bob wins (1:2) clique game for all N in (Nmax(k-1),Nmax(k)] with explicit parameters.
from fractions import Fraction as F
from math import log,lgamma,exp
def lnbin(N,k):
    if N<1e7: return lgamma(N+1)-lgamma(k+1)-lgamma(N-k+1)
    return k*log(N)-lgamma(k+1)
def Nmax(k,r,g):  # largest N (approx from below) with ln[r C(N,k) r^-C(k,2) (1+g)^k] < -1e-6, using C(N,k)<=N^k/k!
    L=(k*(k-1)/2*log(r)-log(r)-k*log(1+g)+lgamma(k+1)-1e-6)/k
    return int(exp(L)*(1-1e-9)) if L>0 else 0
def survives(N,k,r,g,t):
    r=F(r).limit_denominator(1000);g=F(g).limit_denominator(1000);eta=3-r
    M=N;D=1
    for i in range(k):
        if M<=0: return False
        T=(1+1/g)*M/eta
        B=((r-1)*(M-2-D)-M/g)/r
        m=B-2*T/(t+1); M=-((-m.numerator)//m.denominator) ; D+=t   # ceil: size is an integer >= m
    return M>=1
# parameters depend on k only through one (r,g,t) for k; the lower end of the range is Nmax(k-1) with the best parameters used there
R=[2.4,2.45,2.5,2.55,2.6,2.65,2.7,2.75,2.8,2.85,2.9]; G=[5,7,10,14,20,28,40,60,100]; TT=[100,150,220,330,500,750,1100,1600,2300,3500,5000,8000]
def minN(k,cap):  # smallest N surviving & <=Nmax over grid, per params: returns list (lo,hi,params)
    out=[]
    for r in R:
        for g in G:
            hi=Nmax(k,r,g)
            if hi<10:continue
            for t in TT:
                if not survives(hi,k,r,g,t):continue
                lo,h=1,hi
                while h>lo*1.02+1:
                    m=int((lo*h)**.5) if h<1e300 else (lo+h)//2
                    if m<=lo:m=lo+1
                    if survives(m,k,r,g,t):h=m
                    else:lo=m
                out.append((h,hi,(r,g,t)))
    return out
if __name__=="__main__":
    ranges=[]
    for k in range(60,302,1):
        if k<175:
            o=minN(k,None)
        else:
            r,g,t=2.8,100,2000; hi=Nmax(k,r,g); lo=Nmax(k-1,r,g)
            o=[(lo+1,hi,(r,g,t))] if survives(lo+1,k,r,g,t) else []
        for lo,hi,p in o: ranges.append((lo,hi,k,p))
    # chain downward from top
    top=max(x[1] for x in ranges if x[2]==300); cur=top; used=[]
    while True:
        c=[x for x in ranges if x[0]<=cur and x[1]>=cur]
        if not c:break
        b=min(c,key=lambda x:x[0]); 
        used.append(b); 
        if b[0]-1>=cur:break
        cur=b[0]-1
    print("covered down to N0=%.4e"%(cur+1),"up to %.3e"%top,"ranges",len(used)); print(used[-3:])
    import json; json.dump([(str(a),str(b),k,p) for a,b,k,p in used],open("ranges.json","w"))
