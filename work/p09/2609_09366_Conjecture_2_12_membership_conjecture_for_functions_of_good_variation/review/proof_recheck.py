# Independent recheck (review, PROOF part) of g=1 on (0,1), g(1)=d.
# (1) exact rationals, integer beta: solve the triangular system from the definition and
#     compare with d*A(n) = (d-1)*A(n-1) + n^-beta.
# (2) fast recursion in 50-digit arithmetic: n*(n^beta*A(n)-1) should tend to beta*(d-1)
#     (d=2: beta), i.e. n^beta A(n) = 1 + O(1/n).
from fractions import Fraction as Q
from mpmath import mp, mpf
def g(x, d): return d if x == 1 else Q(1)
for d in (Q(2), Q(3,4), Q(5)):
    for b in range(-3, 5):
        a=[Q(0)]; A=[Q(0)]
        for n in range(1, 41):
            f = Q(n)**(-b)
            a.append((f - sum(a[k]*g(Q(k,n), d) for k in range(1,n)))/g(Q(1),d))
            A.append(A[-1]+a[-1])
            assert sum(a[k]*g(Q(k,n),d) for k in range(1,n+1)) == f
            assert d*A[n] == (d-1)*A[n-1] + f
print("exact recursion check ok (n<=40, beta=-3..4, d=2,3/4,5)")
mp.dps = 50
N = 200000
for b in ("-10","-2.5","0","0.5","1","3.7","20"):
    beta = mpf(b); A = mpf(0)
    for n in range(1, N+1):
        w = mpf(n)**(-beta); A = (A + w)/2
        if n in (100, 10000, N): print("beta",b,"n",n,"n^b A(n)=",mp.nstr(A/w,12)," n*(..-1)=",mp.nstr(n*(A/w-1),10))
