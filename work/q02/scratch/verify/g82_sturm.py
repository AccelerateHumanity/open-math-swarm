# independent: own Chebyshev recurrence + own Sturm chain over Q; brute force check of lower bound
from fractions import Fraction as F
from itertools import combinations
import sys
def cheb(N):
    T=[[1],[0,1]]
    for _ in range(N):
        a=[0]+[2*c for c in T[-1]]
        for i,c in enumerate(T[-2]): a[i]-=c
        T.append(a)
    return T
T=cheb(40)
def trim(p):
    while p and p[-1]==0:p.pop()
    return p
def ev(p,x):
    r=0
    for c in reversed(p): r=r*x+c
    return r
def rem(a,b):
    a=a[:]
    while len(a)>=len(b):
        q=a[-1]/b[-1];s=len(a)-len(b)
        for i,c in enumerate(b): a[i+s]-=q*c
        a.pop();trim(a)
    return a
def zeros(A):
    assert len(set(A))==len(A)
    p=[F(0)]*(max(map(abs,A))+1)
    for a in A:
        for i,c in enumerate(T[abs(a)]): p[i]+=c
    trim(p)
    assert ev(p,1)==len(A)
    m=0
    while ev(p,-1)==0:   # divide by (t+1)
        m+=1; q=[F(0)]*(len(p)-1); r=F(0)
        for i in range(len(p)-1,0,-1): r=p[i]-r; q[i-1]=r
        p=q
    ch=[p]
    if len(p)>1:
        ch.append([i*c for i,c in enumerate(p)][1:])
        while True:
            r=rem(ch[-2],ch[-1])
            if not r:break
            k=abs(r[-1]); ch.append([-c/k for c in r])
    def V(x):
        s=[v for v in (ev(q,x) for q in ch) if v!=0]
        return sum((u>0)!=(v>0) for u,v in zip(s,s[1:]))
    return 2*(V(-1)-V(1))+(1 if m else 0)
R=lambda a,b:list(range(a,b+1))
S={1:[0],2:[0,1],3:[-1,1,4],4:[-1,1,2,3],5:[-2,-1,1,2,3],6:[-1,0,1,3,4,7],7:R(-3,-1)+R(1,4),8:R(-3,-1)+R(1,5),
9:[-2,-1,1,2,5,6,7,10,11],10:R(-3,-1)+R(1,7),11:[-5,-3,-1,0,1,3,5,7,8,10,12],12:R(-5,-1)+R(1,7),13:R(-3,-1)+R(1,5)+R(9,13)}
if __name__=="__main__":
    assert zeros([0,1])==1 and zeros([1])==2 and zeros([3])==6 and zeros([-3,3,0])==6 and zeros([0,3])==3 and zeros([0,2])==2 and zeros([1,2])==4
    for n,A in S.items(): print(n,len(A)==n,zeros(A),A)
    # brute force lower bound, |a|<=5 (coefficients, up to sign)
    from itertools import product
    best={}
    for c in product(range(2),*[range(3)]*6):
        n=sum(c)
        if n==0: continue
        A=[0]*c[0]
        for j in range(1,7): A+=[j,-j][:c[j]]
        z=zeros(A)
        if n not in best or z<best[n][0]: best[n]=(z,A)
    for n in sorted(best): print("brute",n,best[n])
