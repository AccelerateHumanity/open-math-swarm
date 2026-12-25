"""Exact K_k-counts of G0 and of competitors (k parts; 3 parts J carry disjoint triangles)."""
from fractions import Fraction as Fr
def mul(ps,k):
    r=[1]
    for p in ps:
        q=[0]*min(len(r)+len(p)-1,k+1)
        for i,a in enumerate(r):
            for j,b in enumerate(p):
                if i+j<=k: q[i+j]+=a*b
        r=q
    return r+[0]*(k+1-len(r))
def N(k,a,q):
    # q in 0..3 exceptional vertices, one cell of each triangle, all parts of size a (a%3==0), n = k*a+q
    J=[1,a,a,a//3]; O=[1,a]
    base=mul([J]*3+[O]*(k-3),k)[k]
    deg=mul([[1,a//3]]*3+[O]*(k-3),k-1)[k-1]
    return base+q*deg
def value(k,a,q):  # normalised gain over (n/k)^k on the same n
    n=k*a+q
    return float((Fr(N(k,a,q))-Fr(n,k)**k)/Fr(a)**(k-1))
for k in (20,21,22,23,30):
    print(k,[round(value(k,3*10**5,q),4) for q in range(4)],'V*=',round(3*(k-1)+(k-21)/9,4))
# corner values of the multiaffine bound
for k in (21,22,30):
    best={}
    for q in range(4):
        for m in range(4):   # m of the three p_j equal 1, the others 1/3
            p=[1.0]*m+[1/3]*(3-m)
            z=0   # Pr[at least 2 zeros]
            for s in range(8):
                b=[(s>>i)&1 for i in range(3)]
                if sum(b)<=1:
                    t=1
                    for i in range(3): t*=p[i] if b[i] else 1-p[i]
                    z+=t
            best[q,m]=(k-1)*(3-m)+q*((k-1)*p[0]*p[1]*p[2]-z)
    print(k,'corners (value,(q,m)):',sorted(((round(v,4),c) for c,v in best.items()),reverse=True)[:4])
