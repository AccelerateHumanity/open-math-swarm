"""Checks for the refutation of Conjecture 7.9 (a),(b) of arXiv:2604.02964.
1) brute force over permutations, n<=8: |Av_n| = C_n, sum of records = C_{n+1}-C_n, number with
   position 2 a record = C_{n-1}, exact E[FS] (formula (1.2), literal index range), pointwise bound.
2) exact E[FS] for larger n from the gap product formula (Prop. 8.1)."""
from fractions import Fraction as F
from itertools import permutations
from collections import Counter, defaultdict
C=[1]
for m in range(200): C.append(C[-1]*2*(2*m+1)//(m+2))
def avoids(p,pat):
    n=len(p)
    for i in range(n):
        for j in range(i+1,n):
            for k in range(j+1,n):
                a,b,c=p[i],p[j],p[k]
                if (c<a<b) if pat==231 else (a<c<b): return False
    return True
def brute(n,pat):
    cnt=Counter()
    for p in permutations(range(n)):
        if not avoids(p,pat): continue
        m=-1;chi=[]
        for x in p: chi.append(int(x<m)); m=max(m,x)
        fs=max([j+1 for j in range(n) if p[j]!=j],default=1)
        cnt[tuple(chi),fs]+=1
    a=sum(cnt.values()); S=sum(w*(n-sum(c)) for (c,_),w in cnt.items()); Q=sum(w for (c,_),w in cnt.items() if c[1]==0)
    assert (a,S,Q)==(C[n],C[n+1]-C[n],C[n-1])
    tot=0
    for (c,f),x in cnt.items():
        for (d,g),y in cnt.items():
            fs=max(sum(c[i:])+sum(d[i:])+i for i in range(1+max(f,g)))
            assert fs+(n-sum(c))+(n-sum(d))+(f==g==1)>=2*n+1+(c[1]==0)*(d[1]==0)
            tot+=fs*x*y
    return F(tot,a*a)
def dp(n):
    """exact E[max over i=1..n+1 of Y_i]; exceeds E[FS] only through pairs with max(FS(u),FS(v))<n"""
    st={(0,0,0):1}
    for i in range(n,0,-1):
        ns=defaultdict(int)
        for (g,h,D),w in st.items():
            for a in ((1,) if i==1 else (0,1)):
                for b in ((1,) if i==1 else (0,1)):
                    ns[0 if a else g+1,0 if b else h+1,max(0,D-(1-a-b))]+=w*(C[g] if a else 1)*(C[h] if b else 1)
        st=ns
    assert sum(st.values())==C[n]**2
    return 2*n-2*F(3*n,n+2)+F(sum(k[2]*w for k,w in st.items()),C[n]**2)
if __name__=="__main__":
    for n in range(2,9):
        a,b=brute(n,231),brute(n,132); assert a==b
        print(n,"E[FS]-2n =",float(a-2*n),"  relaxed DP:",float(dp(n)-2*n),flush=True)
    for n in (10,20,30,40,60,80): print(n,"relaxed DP E-2n =",float(dp(n)-2*n),flush=True)
