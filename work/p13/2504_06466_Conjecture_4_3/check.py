# Brute force s_n from the printed definition; series coefficients exactly; check of the lemma H_n = prod(1+x(1+x)^i).
from itertools import product
from math import comb
def fub(w): return all(a==1+sum(b<a for b in w) for a in w)
def leaders(w): return [w[i] for i in range(len(w)) if i==0 or not w[i-1]<w[i]]
def inc(t): return all(a<b for a,b in zip(t,t[1:]))
def good(u): return inc(leaders((0,)+tuple(u)))      # (0,u) flattened, letters >=1
s=[sum(fub(w) and inc(leaders(w)) for w in product(range(1,n+1),repeat=n)) for n in range(8)]
print("s_0..s_7 brute force      ",s)
def mul(a,b,M):
    c=[0]*(M+1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            if i+j<=M: c[i+j]+=x*y
    return c
def H(n,M):
    p=[1]+[0]*M
    for i in range(1,n+1): p=mul(p,[1]+[comb(i,j) for j in range(M)],M)
    return p
# [x^m]H_n = sum_k C(n,k) F_k(m) (Newton differences); sum_n C(n,k)/2^(n+1) = 1, so the series coefficient is sum_k F_k(m)
def series(M):
    N=2*M+1; T=[H(n,M) for n in range(N+1)]; out=[]
    for m in range(M+1):
        out.append(sum(sum((-1)**(k-j)*comb(k,j)*T[j][m] for j in range(k+1)) for k in range(N+1)))
    return out
print("coefficients 0..9 of series", series(9))
print("floating check             ",[round(sum(H(n,4)[m]/2**(n+1) for n in range(120)),6) for m in range(5)])
for n in range(0,5):
    for m in range(0,7):
        assert sum(good(u) for u in product(range(1,n+1),repeat=m))==H(n,6)[m]
print("lemma H_n verified for n<=4, m<=6")
r=[sum(fub(u) and good(u) for u in product(range(1,m+1),repeat=m)) for m in range(7)]
print("good Fubini rankings, m=0..6", r, r==s[1:8])
