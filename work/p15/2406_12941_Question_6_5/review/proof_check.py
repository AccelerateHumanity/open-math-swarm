"""Independent recheck (reviewer, part PROOF) of the argument in solution.lean.
A: a_k(n) by a transfer DP on the last t parked spots; Newton expansion at n=m-1.
B: w(U) by enumerating lists; invariance under run lengths (order of runs too), support, a_k(n)=sum w(c) binom.
"""
from itertools import product
from math import comb, factorial
from collections import defaultdict
def counts(t,m,n):
    st={():[1]+[0]*m}
    for _ in range(m):
        new={}
        for s,v in st.items():
            occ=set(s)
            for a in range(n):
                q=a
                while q in occ: q+=1
                if q>=n: break      # larger a would fail as well (all of a..n-1 occupied)
                ns=(s+(q,))[-t:]
                w=new.setdefault(ns,[0]*(m+1))
                if q==a:
                    for k in range(m): w[k+1]+=v[k]
                else:
                    for k in range(m+1): w[k]+=v[k]
        st=new
    return [sum(v[k] for v in st.values()) for k in range(m+1)]
def partA():
    bad=0; tests=0; below=[]
    for m in range(2,7):
        for t in range(1,m+2):
            top=2*m+1
            T={n:counts(t,m,n) for n in range(max(1,m-2),top+1)}
            if m==3 and t<3: print("mpf_{3,3}(t=%d) ="%t,sum(T[3]))
            if m==4 and t<4: print("mpf_{4,4}(t=%d) ="%t,sum(T[4]))
            for n in range(m-1,top+1):      # Prop 6.4 of the paper
                if t<=m-1 and n>=2:
                    assert T[n][1]==factorial(t-1)*(n-m+1)*t**(m-t)
                if n>=t:
                    if t<=m-1: assert T[n][m]==factorial(n)//factorial(n-t)*(n-t)**(m-t)
            for k in range(1,m+1):
                d=[T[n][k] for n in range(m-1,top+1)]; c=[]
                while d: c.append(d[0]); d=[y-x for x,y in zip(d,d[1:])]
                tests+=1
                if any(c[k+1:]) or c[k]<=0 or min(c)<0: bad+=1; print("FAIL",t,m,k,c)
                if m-2>=1:
                    pred=sum(c[j]*((-1)**j) for j in range(k+1))
                    if pred!=T[m-2][k]: below.append((t,m,k))
                if m in(3,4) and t==2: print("t=2 m=%d k=%d newton coeffs at n=m-1:"%(m,k),c)
    print("A: cases",tests,"failures",bad,"; formula fails at n=m-2 in",len(below),"cases, e.g.",below[:4])
def runs(U):
    r=[];p=None
    for u in sorted(U):
        if u-1==p: r[-1]+=1
        else: r.append(1)
        p=u
    return tuple(r)
def partB():
    for m,t in [(m,t) for m in (2,3,4) for t in range(1,m+1)]+[(5,1),(5,2),(5,3)]:
        n=2*m-1; w=defaultdict(int)
        for a in product(range(n),repeat=m):
            p=[];l=0
            for x in a:
                q=x; occ=p[-t:]
                while q in occ: q+=1
                if q>=n: break
                l+=q==x; p.append(q)
            else: w[l,frozenset(p)]+=1
        W={}
        from itertools import combinations
        for r in range(1,m+1):
            for U in combinations(range(n),r):
                for k in range(1,m+1):
                    v=w.get((k,frozenset(U)),0); key=(k,tuple(sorted(runs(U))))
                    assert W.setdefault(key,v)==v
                    if v: assert len(runs(U))<=k
        for k in range(1,m+1):
            assert any(v and kk==k and len(c)==k for (kk,c),v in W.items())
        comps={runs([i for i in range(n) if b>>i&1]) for b in range(1,2**n) if bin(b).count('1')<=m}
        for nn in range(m-1,n+3):
            C=counts(t,m,nn)
            for k in range(1,m+1):
                assert C[k]==sum(W[k,tuple(sorted(c))]*comb(nn+1-sum(c),len(c)) for c in comps)
    print("B: weights depend only on multiset of run lengths, r<=k, r=k occurs, sum formula: ok")
partA(); partB()
