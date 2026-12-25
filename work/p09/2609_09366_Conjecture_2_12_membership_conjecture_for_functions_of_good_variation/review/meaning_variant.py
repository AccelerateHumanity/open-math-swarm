# Profile h(x)=1+x on (0,1), h(1)=1/4: positive, bounded, one discontinuity, NOT a.e. constant.
# Solve sum_{k<=n} a_k h(k/n) = n^(-beta) exactly; check |a_{n+1}|>=3|a_n| and |A(n)|>=|a_n|/2.
from fractions import Fraction as F
def run(beta, N, h, d):
    a=[None]; A=F(0); out=[]
    for n in range(1,N+1):
        s=sum(a[k]*h(F(k,n)) for k in range(1,n))
        a.append((F(1,n**beta)-s)/d); A+=a[n]; out.append(A)
    return a,out
for b in (1,2,3,7):
    a,A=run(b,60,lambda x:1+x,F(1,4))
    r=min(abs(a[n+1]/a[n]) for n in range(1,60))
    ok=all(abs(A[n-1])>=abs(a[n])/2 for n in range(1,61))
    print("h: beta",b,"min ratio",float(r),"|A|>=|a|/2:",ok,"A(60)=%.3e"%float(A[-1]))
for b in (1,2,3,7):  # accepted counterexample
    a,A=run(b,200,lambda x:1,F(2)); print("gc: beta",b,"n^b A(n) at 200:",float(A[-1]*200**b))
