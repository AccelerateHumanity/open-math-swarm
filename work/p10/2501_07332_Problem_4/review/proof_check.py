"""Independent recheck of the proof of arXiv:2501.07332 Problem 4 (review: PROOF).
A. For all finite fields q <= QA, all n | q-1: compute by exact cyclotomic counting
   N = #{x : x, 1-x in X_0}; report every (q,n) with N = 0, flag q > n^4+5.
   Also list all (q,n) satisfying the full Comer conditions.
B. For small q: Jacobi sums numerically: J(1,1)=q-2, |J|<=sqrt q otherwise,
   sum_{j,k<n} J(chi^j,chi^k) = n^2 N, and orthogonality."""
import sys, cmath, math
from itertools import product
def factor(m):
    r=[];d=2
    while d*d<=m:
        while m%d==0: r.append(d); m//=d
        d+=1
    if m>1: r.append(m)
    return r
def field(p,k):
    """return exp table (elements as ints base p) and add function, via a primitive polynomial"""
    q=p**k; ps=set(factor(q-1))
    if k==1:
        for g in range(1,p):
            if all(pow(g,(p-1)//r,p)!=1 for r in ps): break
        e=[1]
        for _ in range(q-2): e.append(e[-1]*g%p)
        return e
    for c in product(range(p),repeat=k):     # x^k = sum c_i x^i
        if c[0]==0: continue
        v=[1]+[0]*(k-1); one=v[:]; e=[]
        for i in range(q-1):
            e.append(sum(a*p**j for j,a in enumerate(v)))
            t=v[-1]; v=[(( v[j-1] if j else 0)+t*c[j])%p for j in range(k)]
            if v==one: break
        if len(e)==q-1 and v==one: return e
def main(QA,QB):
    zero=[];rep=[];cnt=0;big=0;bad=0
    for q in range(2,QA+1):
        f=factor(q)
        if len(set(f))!=1: continue
        p,k=f[0],len(f); e=field(p,k); assert len(set(e))==q-1
        lg=[None]*q
        for i,x in enumerate(e): lg[x]=i
        def add(a,b):
            if k==1: return (a+b)%p
            r=0;m=1
            while a or b: r+=(a%p+b%p)%p*m; a//=p;b//=p;m*=p
            return r
        hm=(0 if p==2 else (q-1)//2)
        # zech: Z[i] = log(1 - g^i)
        Z=[lg[add(1,e[(i+hm)%(q-1)])] for i in range(q-1)]
        assert Z.count(None)==1
        for n in range(1,q):
            if (q-1)%n: continue
            cnt+=1
            N=sum(1 for i in range(0,q-1,n) if Z[i] is not None and Z[i]%n==0)
            if q>n**4+5:
                big+=1
                if N==0: bad+=1; print("COUNTEREXAMPLE",q,n)
            if N==0:
                zero.append((q,n))
                # full conditions: symmetric; 1 = x+y with x in X_i,y in X_j for ... every coset
                if hm%n==0:
                    # X_a+X_b contains X_c iff exists x in X_{a-c}, 1-x in X_{b-c}
                    S={(i%n,Z[i]%n) for i in range(q-1) if Z[i] is not None}
                    ok=all(((a,b) in S)!=(a==b==0) for a in range(n) for b in range(n))
                    # (a,b)=(i-c,j-c); (0,0) forbidden, all others needed; 0 in X_i+X_i by symmetry
                    if ok: rep.append((q,n))
            if q<=QB:
                w=[cmath.exp(2j*math.pi*i/n) for i in range(n)]
                tot=0
                for a in range(n):
                    for b in range(n):
                        J=0
                        # trivial character is 0 at 0 (Mathlib convention)
                        for i in range(q-1):
                            if Z[i] is not None: J+=w[a*i%n]*w[b*Z[i]%n]
                        tot+=J
                        if a==b==0: assert abs(J-(q-2))<1e-6
                        else: assert abs(J)<=math.sqrt(q)+1e-6,(q,n,a,b,abs(J))
                        if a and b and (a+b)%n: assert abs(abs(J)-math.sqrt(q))<1e-6
                        if a and b and (a+b)%n==0: assert abs(J+w[a*hm%n])<1e-6
                        if (a==0)!=(b==0): assert abs(J+1)<1e-6
                assert abs(tot-n*n*N)<1e-5
    print("pairs",cnt,"with q>n^4+5:",big,"violations",bad)
    pp=[(q,n) for q,n in zero if len(factor(q))>1]
    print("N=0 pairs:",len(zero),"largest q/n^4:",max((q/n**4,q,n) for q,n in zero if n>1))
    print("full Comer reps:",rep); print("of these prime powers:",[r for r in rep if len(factor(r[0]))>1])
main(int(sys.argv[1]),int(sys.argv[2]))
