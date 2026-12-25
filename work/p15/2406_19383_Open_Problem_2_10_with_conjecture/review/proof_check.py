"""Independent recheck of the proof: symbolic identities, exact rational one-step inequalities, exact DP."""
from fractions import Fraction as Fr
import sympy as sp, numpy as np
B,n,s,m,a,x=sp.symbols('B n s m a x')
D=B*n+s**2;P=B*(n+1)+(s+1)**2;Q=B*(n+1)+(s-1)**2;t=s**2
print("mean identity",sp.expand((1+m)/2*Q+(1-m)/2*P-(D+B+1-2*s*m))==0)
print("key identity",sp.expand(n*P*Q-B*n**2-(n+1)*(D+B+1-2*s*m)*D-((2*s*m*D*(n+1)-2*a*t*D)+(2*a-1)*t**2+n*t*((2*a-1)*B-4)+t*(n-B-1)+n*(B+1)))==0)
Px=B*(n+1)+(s+x)**2
print("far identity",sp.expand((n+1)*D-n*Px-(s**2-n*x**2-2*n*s*x))==0)
print("P lower identity",sp.expand((s+x)**2-(s**2/2+(s+2*x)**2/2-x**2))==0)
half=Fr(1,2)
# (name, h, a, d): h given exactly; a<h'(1/2); cone condition (h-1/2)x>=a x^2 for |x|<d re-tested on the grid
def bad(y):
    z=y-half
    if abs(z)<Fr(1,10): return half+Fr(7,10)*z+Fr(3,2)*z*z
    return Fr(0) if z>0 else Fr(1)      # hostile (towards the origin) outside
cases=[("ERW slope 3/4",lambda y:half+Fr(3,4)*(y-half),Fr(7,10),Fr(1,2)),
 ("h=y-(y-1/2)^3, slope 1",lambda y:y-(y-half)**3,Fr(9,10),Fr(3,10)),
 ("hostile outside, slope 7/10",bad,Fr(3,5),Fr(1,20))]
U=lambda B,n,s:Fr(n)/(B*n+s*s)
for name,h,a_,d in cases:
    B_=max(Fr(1),4/(2*a_-1)); N=int(max(B_+1,B_/d**2+1))+1; c=1/(72*B_*B_); C=2*(B_+3)/d**4
    viol=cone=0; tot=0
    for nn in [N,N+1,N+2,N+3,2*N+1]:
        step=max(1,nn//4000)
        S=set(range(-nn,nn+1,2*step))|set(k for k in range(-nn,nn+1,2) if abs(k)<300)
        for k in S:
            y=(1+Fr(k,nn))/2;H=h(y);assert 0<=H<=1
            if abs(y-half)<d and (H-half)*(y-half)<a_*(y-half)**2: cone+=1
            l=H*U(B_,nn+1,k+1)+(1-H)*U(B_,nn+1,k-1)
            r=U(B_,nn,k)-(c/nn if k*k<=B_*nn else 0)+C/nn**2
            viol+=l>r; tot+=1
            if abs(k)<d*nn: viol+= l>U(B_,nn,k)-(c/nn if k*k<=B_*nn else 0)
    print(name,"B",B_,"N",N,"tested",tot,"violations",viol,"cone failures",cone)
# exact (floating) law of S_n by DP: P(no zero in (n0,T])
def survive(eta,n0,T,q=.3):
    v=np.zeros(2*T+3);o=T+1;v[o+1]=q;v[o-1]=1-q;k=np.arange(-T-1,T+2);out={}
    for i in range(1,T):
        H=np.clip(.5+eta*k/(2*i),0,1)
        w=np.zeros_like(v);w[1:]+=v[:-1]*H[:-1];w[:-1]+=v[1:]*(1-H[1:]);v=w
        if i+1>n0:v[o]=0
        if i+1 in(2*n0,10*n0,100*n0):out[i+1]=round(v.sum(),4)
    return out
for eta in(.75,1.0,.5,.3):print("eta",eta,"P(no zero in (100,T])",survive(eta,100,10000))
