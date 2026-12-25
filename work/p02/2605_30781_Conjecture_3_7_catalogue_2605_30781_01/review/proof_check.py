"""Independent check of the prose proof: (A) facet-type lists and closed forms in the box, p,q<=PM;
(B) direct iteration on all vertex subsets (no types used) against the closed forms, n+m<=NM."""
from itertools import product
PM,NM=12,11
def ideal(t,p,q,x):
    a,b,i,j=x; s=i+j
    if t==0 or t==p+q+4: return a+b+s<=2 and a*j==0 and b*i==0 and i*j==0
    if t==1: return max(i,j)<=1 and a+b<=1 and a*i==0 and b*j==0
    if t==2: return b+j==0 or a+i==0 or s==0
    if t==3: return a+b<=1 and not(b and j==q) and not(a and i==p)
    if t==4:
        return {(1,1):s<=p+q-2,(0,1):not(i==p and j>=q-1),(1,0):not(j==q and i>=p-1),(0,0):s<p+q}[a,b]
    r=p+q+4-t
    if a and b: return s<=r-2
    if b: return (s<=r or (i==0 and j<=r+1)) and not(j==q and s==r)
    if a: return (s<=r or (j==0 and i<=r+1)) and not(i==p and s==r)
    return s<=r+1 or (i==0 and j<=r+2) or (j==0 and i<=r+2)
def gens(t,p,q):   # facet types as listed in the prose
    if t==0: L=[(0,0,2,0),(0,0,0,2),(1,0,1,0),(0,1,0,1),(1,1,0,0)]
    elif t==1: L=[(0,0,1,1),(0,1,1,0),(1,0,0,1)]
    elif t==2: L=[(1,0,p,0),(0,1,0,q),(1,1,0,0)]
    elif t==3: L=[(0,0,p,q),(0,1,p,q-1),(1,0,p-1,q)]
    elif t==4: L=[(1,1,p-2,q),(1,1,p-1,q-1),(1,1,p,q-2),(0,1,p-1,q),(1,0,p,q-1)]
    else:
        r=p+q+4-t
        L=[(1,1,i,r-2-i) for i in range(r-1)]
        L+=[(0,1,i,r-i) for i in range(1,r+1) if r-i<q]+[(0,1,0,r+1),(0,1,r-1-q,q)]
        L+=[(1,0,r-j,j) for j in range(1,r+1) if r-j<p]+[(1,0,r+1,0),(1,0,p,r-1-p)]
        L+=[(0,0,i,r+1-i) for i in range(1,r+1)]+[(0,0,0,r+2),(0,0,r+2,0)]
    return {x for x in L if 0<=x[2]<=p and 0<=x[3]<=q}
le=lambda x,y: all(u<=v for u,v in zip(x,y))
for p,q in product(range(1,PM+1),repeat=2):
    if p+q<3: continue
    B=list(product((0,1),(0,1),range(p+1),range(q+1)))
    for t in range(p+q+4):
        I={x for x in B if ideal(t,p,q,x)}
        M={x for x in I if not any((x[:k]+(x[k]+1,)+x[k+1:]) in I for k in range(4))}
        G=gens(t,p,q); assert M==G,(p,q,t,M^G)
        assert {x for x in B if not any(le(g,x) for g in G)}=={x for x in B if ideal(t+1,p,q,x)},(p,q,t)
        if t>=2: assert max(map(sum,I))>=3
print("A ok",PM)
for n in range(2,NM):
  for m in range(2,NM+1-n):
    N=n+m; A=(1<<n)-1; p,q=n-1,m-1
    ty=lambda S:(S&1,S>>n&1,bin(S&A&~1).count('1'),bin(S>>(n+1)).count('1'))
    T=[ty(S) for S in range(1<<N)]
    def edge(S):
        v=[k for k in range(N) if S>>k&1]
        return len(v)<2 or (len(v)==2 and ((v[0]<n)==(v[1]<n) or v==[0,n]))
    D0=D=[edge(S) for S in range(1<<N)]
    t=0
    while True:
        up=[D[S] and not any(not S>>v&1 and D[S|1<<v] for v in range(N)) for S in range(1<<N)]
        for v in range(N):
            for S in range(1<<N):
                if S>>v&1 and up[S^(1<<v)]: up[S]=True
        D=[not u for u in up]; t+=1
        if N>4: assert D==[bool(ideal(t,p,q,x)) for x in T],(n,m,t)
        if D==D0: break
    assert t==(2 if N==4 else N+2); 
print("B ok",NM)
