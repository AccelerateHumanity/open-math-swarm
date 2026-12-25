"""Independent check of T_{a,k} = sum_j C(k,j) f^(k-j) H_{a,j}, where H_{a,j} counts the
permutations all of whose j primitive slots are marked. For k>=a this gives Conjecture 1."""
from math import comb
from collections import defaultdict
N=9
def grow(n):
    # all 1324-avoiders of [n], by inserting the maximum
    L=[()]
    for m in range(1,n+1):
        M=[]
        for w in L:
            for i in range(m):
                # inserting max at i: forbidden iff a 132 lies before position i
                p=w[:i]; bad=False
                for y in range(1,len(p)):
                    lo=min(p[:y])
                    if any(lo<p[z]<p[y] for z in range(y+1,len(p))): bad=True;break
                if not bad: M.append(w[:i]+(m,)+w[i:])
        L=M; yield m,L
T=defaultdict(int);H=defaultdict(int);S={0:1}
for n,L in grow(N):
    S[n]=len(L)
    for w in L:
        q=w.index(n)
        for a in range(1,n):
            p=w.index(a)
            if p<q and all(w.index(b)>q for b in range(1,a)):
                k=q-p;T[a,k,n]+=1
                cuts=list(w[p+1:q+1]) # slot i = values in (c_{i-1}, c_i]
                suf=w[q+1:];mk=set()
                for i,x in enumerate(suf):
                    if x<a:
                        o=next((y for y in suf[i:] if y>a),None)
                        if o is not None: mk.add(sum(c<o for c in cuts))
                if len(mk)==k:H[a,k,n]+=1
print("avoiders",S)
for a in range(1,N+1):
    T[a,0,a]=H[a,0,a]=S[a-1]
f=[0]+[T[1,1,n+1] for n in range(1,N)]+[0]
def mul(u,v):return [sum(u[i]*v[n-i] for i in range(n+1)) for n in range(N+1)]
F=[[1]+[0]*N]
for _ in range(N):F.append(mul(F[-1],f))
c=d=0
for a in range(1,N+1):
    t=lambda X,k:[X[a,k,n] for n in range(N+1)]
    for k in range(0,N):
        top=N-1 if k==N-1 else N
        r=[0]*(N+1)
        for j in range(k+1):
            m=mul(F[k-j],t(H,j)); r=[x+comb(k,j)*y for x,y in zip(r,m)]
        assert r==t(T,k),(a,k,r,t(T,k)); c+=1
        if k>=a:
            r=[0]*(N+1)
            for j in range(k+1):
                m=mul(F[j],t(T,k-j)); r=[x+(-1)**j*comb(k,j)*y for x,y in zip(r,m)]
            assert not any(r); d+=1
print("forward identity",c,"pairs (a,k); Conjecture 1(i)",d,"pairs; all coefficients up to n =",N)
