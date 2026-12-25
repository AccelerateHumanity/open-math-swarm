"""Counterexample check: S_m = words with an odd number of occurrences of a^(2m) b' (b' any letter != a),
that neither begin nor end with a^m.  (1) brute-force product-freeness; (2) densities by dynamic programming."""
from itertools import product
def cnt(w,m):
    r=c=0
    for x in w:
        if x==0: r+=1
        else:
            c+= r>=2*m; r=0
    return c
def inS(w,m): return cnt(w,m)%2==1 and any(w[:m]) and any(w[-m:]) and len(w)>=m
for q,m,N in ((2,1,16),(2,2,18),(3,1,10),(3,2,11)):
    tot=0
    for n in range(1,N+1):
        for w in product(range(q),repeat=n):
            if inS(w,m):
                tot+=1
                assert not any(inS(w[:i],m) and inS(w[i:],m) for i in range(1,n))
    print("product-free up to length",N,"q,m=",q,m,"size",tot)
def dens(m,n):   # q=2, layers n; state (leading run finished/len, run, parity cnt, #a mod 2, #b mod 2)
    from collections import defaultdict
    st={(0,0,0,0):1.0}  # (run, capped 2m ; parity ; #a ; #b), started: first m letters not all a handled by lead flag
    st={(0,True,0,0,0):1.0}; out=[]
    for i in range(1,n+1):
        t=defaultdict(float)
        for (r,lead,p,x,y),v in st.items():
            if not(lead and r+1>=m): t[(min(r+1,2*m),lead,p,1-x,y)]+=v/2
            t[(0,False,p^(r>=2*m),x,1-y)]+=v/2
        st=t
        S=[(k,v) for k,v in st.items() if k[2] and k[0]<m]
        out.append((sum(v for k,v in S),)+tuple(sum(v for k,v in S if g(k)==0) for g in (lambda k:k[3],lambda k:k[4],lambda k:k[3]^k[4])))
    return out
def brute(m,n):
    W=[w for w in product(range(2),repeat=n) if inS(w,m)]
    a=lambda w:w.count(0)%2
    b=lambda w:w.count(1)%2
    return tuple(len(l)/2**n for l in (W,[w for w in W if a(w)==0],[w for w in W if b(w)==0],[w for w in W if n%2==0]))
for m in (1,2,3):
    o=dens(m,14)
    for n in (8,13,14): assert max(abs(x-y) for x,y in zip(o[n-1],brute(m,n)))<1e-12
for m,n in ((2,2000),(3,6000),(4,20000),(5,60000)):
    o=dens(m,n)[-n//5:]
    print("m",m,"window density of S, S minus O_{a}, O_{b}, O_{a,b}:",[round(sum(x[i] for x in o)/len(o),5) for i in range(4)],"bound 1/2-2^(1-m) =",.5-2**(1-m))
