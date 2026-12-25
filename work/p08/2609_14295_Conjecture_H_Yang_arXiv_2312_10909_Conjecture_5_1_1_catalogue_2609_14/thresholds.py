"""Exact integer search for the largest failure of L_m(Delta^k f)(n) >= 0, f = p or pbar
(forward differences, Yang arXiv:2312.10909), for all 110 entries of Tables 1 and 2.
Lists, for each entry: printed threshold, largest n<=N with L<0, number of failures at or after the printed threshold."""
import sys
from math import comb
f=sys.argv[1]; N=int(sys.argv[2]); M=N+40
TP=["70 301 738 1413 2346 3557 5062 6873 9006 11467 14270","138 451 986 1767 2816 4151 5786 7733 10006 12613 15566","234 637 1272 1767 3334 4795 6562 8649 11064 13819 16922","362 859 1602 2609 2346 5491 7394 9619 12180 15083 18340","522 1121 1974 3101 4518 6241 8280 10649 13356 16411 19822"]
TB=["7 50 142 294 509 799 1167 1616 2146 2778 3497","21 89 208 390 641 967 1371 1859 2440 3111 3785","45 131 277 489 773 1126 1575 2105 2722 3435 4241","69 179 352 588 908 1300 1779 2345 3001 3753 4601","98 232 429 698 1045 1473 1985 2587 3282 4073 4963"]
T=[list(map(int,r.split())) for r in (TP if f=='p' else TB)]
# recurrences: Euler pentagonal / Gauss square numbers
if f=='p':
    ex=[];j=1
    while j*(3*j-1)//2<=M:
        s=1 if j%2 else -1; ex+=[(j*(3*j-1)//2,s),(j*(3*j+1)//2,s)]; j+=1
else:
    ex=[(j*j,2 if j%2 else -2) for j in range(1,int(M**.5)+2)]
a=[1]
for n in range(1,M+1):
    t=0
    for e,s in ex:
        if e>n: break
        t+=s*a[n-e]
    a.append(t)
for k in range(1,6):
    a=[a[i+1]-a[i] for i in range(len(a)-1)]
    neg=[[] for _ in range(12)]; zero=[0]*12
    # recursion-free evaluation using shared products a[c-i]a[c+i], c=n+m
    C=[[(-1)**i*comb(2*m,m+i) for i in range(m+1)] for m in range(12)]
    for c in range(1,N+1):
        s=[a[c-i]*a[c+i] if c>=i else 0 for i in range(12)]
        for m in range(1,min(11,c)+1):
            r=C[m]
            v=r[0]*s[0]+2*sum(r[i]*s[i] for i in range(1,m+1))   # = 2 L_m(n), n=c-m
            if v<0: neg[m].append(c-m)
    for m in range(1,12):
        t=T[k-1][m-1]; bad=[n for n in neg[m] if n>=t]; last=neg[m][-1] if neg[m] else None
        print(f,'k',k,'m',m,'printed',t,'last_failure',last,'failures_from_printed',len(bad),'FALSE '+str(bad[:4])+(' all even' if all(n%2==0 for n in bad) else ' all odd' if all(n%2 for n in bad) else ' mixed') if bad else 'ok',flush=True)
