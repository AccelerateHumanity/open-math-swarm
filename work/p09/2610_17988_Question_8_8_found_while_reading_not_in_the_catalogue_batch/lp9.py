# q=1 "simplex" family: a lattice vertices, b half vertices, box data A+_j,A-_j>=0 (degree j<a+b), E=A+-A-=(1+t)^{b-1}c
# h=sum A+ (1+(b-1)t)+A- bt , g=1/2[(1+t)(A+ + A-)+c(1-t)^b].  maximise g_{3P,i}/h_{3P,i}
import sys, numpy as np
from scipy.optimize import linprog
from lp6 import mul,pw
def run(a,b,m):
    p=a+b;n=p
    J=[1]*m;S=[(-1)**j for j in range(m)]
    A=pw(J,p+1);B=mul(pw(J,p),S)
    M=a+b  # degrees 0..a+b-1 ; variables A+ (M), A-(M), c (a+1)
    nv=2*M+a+1
    pb=pw([1,1],b-1); om=pw([1,-1],b)
    ev=lambda P,k: P[k] if 0<=k<len(P) else 0
    Hrow=lambda i:[ev(A,m*i-j)+(b-1)*ev(A,m*i-j-1) for j in range(M)]+[b*ev(A,m*i-j-1) for j in range(M)]+[0]*(a+1)
    T1=mul([1,1],B);T2=mul(om,B)
    Grow=lambda i:[ev(T1,m*i-j)/2 for j in range(M)]*2+[ev(T2,m*i-j)/2 for j in range(a+1)]
    Eq=[]
    for k in range(M):
        r=[0]*nv;r[k]=-1;r[M+k]=1
        for j in range(a+1): r[2*M+j]=ev(pb,k-j)
        Eq.append(r)
    out=[]
    for i in range(1,n+1):
        h=Hrow(i);g=Grow(i)
        sc=[1/float(max(h[j],1)) for j in range(2*M)]; sc+= [1/float(max(abs(x),1)) for x in g[2*M:]]
        AE=np.array([[float(x)*s for x,s in zip(r,sc)] for r in Eq]); AE/=np.abs(AE).max(axis=1,keepdims=True)
        AE=np.vstack([AE,[float(x)*s for x,s in zip(h,sc)]]); be=[0]*M+[1]
        for sg in(1,-1):
            r=linprog([-sg*float(x)*s for x,s in zip(g,sc)],A_eq=AE,b_eq=be,bounds=[(0,None)]*(2*M)+[(None,None)]*(a+1),method='highs')
            out.append((round(-r.fun,4) if r.status==0 else -r.status,i,sg))
    return max(out),sorted(out)[-3:]
if __name__=='__main__':
    for m in (3,):
        for b in (2,3,4,6,8,10,12):
            for a in (0,2,4,8,12,16,20,25):
                print(m,'a',a,'b',b,run(a,b,m)[1],flush=True)
