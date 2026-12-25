# F_w(x) = sum over pairs (P,Q), |P|=|Q|, w_P = w_Q of x^{|P|}; maxocc(w) >= F_w(x)/(1+x)^n.
import math, random, sys
def logF(w,x):
    n=len(w); prev=[0.0]*(n+1)  # work in scaled floats
    prev=[1.0]*(n+1); logscale=0.0
    for i in range(1,n+1):
        cur=[1.0]+[0.0]*n
        for j in range(1,n+1):
            v=prev[j]+cur[j-1]-prev[j-1]
            if w[i-1]==w[j-1]: v+=x*prev[j-1]
            cur[j]=v
        prev=cur
    return math.log(prev[n])
def rate(w,x): return math.exp(logF(w,x)/len(w))/(1+x)
n=int(sys.argv[1]) if len(sys.argv)>1 else 120
for x in [0.3,0.4,0.5,0.6,0.8]:
    res={}
    res['rand']=min(rate([random.randint(0,1) for _ in range(n)],x) for _ in range(3))
    for p in ['01','0011','000111','0001100111','001','011']:
        w=[int(c) for c in (p*n)[:n]]; res[p]=rate(w,x)
    print(x,{k:round(v,4) for k,v in res.items()})
