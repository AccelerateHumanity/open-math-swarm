"""Exact sanity checks.
(1) For 0<p<1/3 and weights w>=0 of sum 1: P_p[w(T)>p] > p, unless some w_i >= 1-p.
    Critical p (p equal to a subset sum of w) are included, since those are the delicate ones.
(2) Conjecture 3 itself for concrete (n,k), via the hypergeometric count, for integer weight shapes."""
from fractions import Fraction as F
from itertools import combinations_with_replacement as cwr
from math import comb
def dist(w):
    m=len(w); r=[]
    for T in range(1<<m):
        r.append((sum(w[i] for i in range(m) if T>>i&1), bin(T).count('1')))
    return r
best={}; bad=0; cnt=0
for m in range(1,7):
    for w in cwr(range(1,8 if m<6 else 6),m):
        s=sum(w); D=dist(w)
        ps={F(a,s) for a in range(1,s) if 3*a<s}|{F(j,60) for j in range(1,20)}
        for p in ps:
            if any(F(x,s)>=1-p for x in w): continue
            P=sum(p**c*(1-p)**(m-c) for v,c in D if F(v,s)>p)
            cnt+=1
            if P<=p: bad+=1; print("VIOLATION",w,p,P)
            if m>1 and (m not in best or P/p<best[m][0]): best[m]=(P/p,w,p)
print("tested",cnt,"violations",bad)
for m in best: print(m,float(best[m][0]),best[m][1:])
# finite (n,k): count of k-sets, x_j = w_j n a - a
worst=None; fails=[]
for m in range(1,6):
    for w in cwr(range(1,6),m):
        s=sum(w); D=dist(w)
        for k in (6,10,20,40,80):
            for n in {3*k+1,3*k+2,(31*k)//10,(13*k)//4,(7*k)//2,4*k-1,4*k+1,5*k+2}:
                N=sum(comb(n-m,k-c) for v,c in D if v*n>=k*s and k>=c)
                if N<comb(n-1,k-1): fails.append((w,n,k,N/comb(n-1,k-1)))
print("finite fails",len(fails)); 
for f in sorted(fails,key=lambda f:-f[1]/f[2])[:15]: print(f,f[1]/f[2])
