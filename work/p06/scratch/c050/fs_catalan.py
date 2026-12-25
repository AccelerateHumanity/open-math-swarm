# exact E[FS(u,v)] for u,v uniform in Av_n(231): by gap product formula (Prop 8.1), and brute force check
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations
import sys
N=90
C=[1]
for m in range(N+2): C.append(C[-1]*2*(2*m+1)//(m+2))
def dist(n):
    # Y_i = 2n-(i-1)-rec_u(>=i)-rec_v(>=i), i=1..n+1 ; Y_{n+1}=n.
    # scan i from n down to 1; state: (gap since next record for u, same for v, M=max so far minus current)
    # start Y_{n+1}=n ; Y_i = Y_{i+1} +1 - a_i - b_i.  D=max_{j>=i}Y_j - Y_i ; sum of Y_1 = 2n-R_u-R_v
    # E max = E[Y_1]+E[D_1]
    from collections import defaultdict
    st={(0,0,0):1}
    for i in range(n,0,-1):
        ns=defaultdict(int)
        for (g,h,D),w in st.items():
            for a in ((1,) if i==1 else (0,1)):
                wa=w*(C[g] if a else 1); g2=0 if a else g+1
                for b in ((1,) if i==1 else (0,1)):
                    d=D-(1-a-b)
                    if d<0:d=0
                    ns[(g2,0 if b else h+1,d)]+=wa*(C[h] if b else 1)
        st=ns
    tot=sum(st.values()); assert tot==C[n]**2
    ED=F(sum(d*w for (_,_,d),w in st.items()),tot)
    ER=F(3*n,n+2)
    return 2*n-2*ER+ED
def brute(n):
    from collections import Counter
    cnt=Counter()
    for p in permutations(range(n)):
        if any(p[k]<p[i]<p[j] for i in range(n) for j in range(i+1,n) for k in range(j+1,n)): continue
        m=-1;r=[]
        for x in p:
            r.append(int(x<m)); m=max(m,x)
        cnt[tuple(r)]+=1
    s=t=0
    for u,a in cnt.items():
        for v,b in cnt.items():
            fu=max([j+1 for j in range(n) if u[j]],default=1);fv=max([j+1 for j in range(n) if v[j]],default=1)
            fs=max(sum(u[i-1:])+sum(v[i-1:])+i-1 for i in range(1,2+max(fu,fv)))
            s+=fs*a*b;t+=a*b
    return F(s,t)
for n in (2,3,4,5,6): print(n,dist(n),brute(n))
for n in (10,20,30,40,60): print(n,float(dist(n)-2*n),flush=True)
