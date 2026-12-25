"""k<n: check the termwise facts used in the proof (strictness etc.) for all types, r<=9, m<=4, and the conclusion for 6<=n<=13"""
from exact import *
for n in range(6,14):
    for k in range(2,n):
        for r in range(2,k+1):
            t=M(poly((),(1,)),1,n,k,r)
            for d in range(2,min(k,2*r)+1):
                for c,p in types(d,n-k):
                    if M(poly(c,p),d,n,k,r)>=t: print('FAIL',n,k,r,c,p)
print('conclusion ok unless FAIL printed')
w={}
for m in range(1,5):
    for r in range(2,10):
        S=E(poly((),(1,)),1,r,m)[0]
        for d in range(2,2*r+1):
            for c,p in types(d,m):
                for a,e in E(poly(c,p),d,r,m).items():
                    if e>=comb(d-1,a)*S: w.setdefault((r,m,d,a),[]).append((c,p,e,comb(d-1,a)*S))
for x in w.items(): print('nonstrict term',x)
