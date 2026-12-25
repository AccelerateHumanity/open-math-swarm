"""Independent check of B_{k,h}(q) straight from the definition in arXiv:2412.19593, Section 4.
Roots are generated from a Cartan matrix A[i][j] = <alpha_i, alpha_j^vee> in simple-root coordinates."""
from collections import Counter
def cartan(t,n):
    A=[[2 if i==j else 0 for j in range(n)] for i in range(n)]
    def e(i,j,a=-1,b=-1): A[i][j]=a;A[j][i]=b
    if t=='G': e(0,1,-1,-3); return A
    if t=='F': e(0,1);e(1,2,-2,-1);e(2,3);return A
    if t=='D':
        for i in range(n-2): e(i,i+1)
        e(n-3,n-1); return A
    for i in range(n-1): e(i,i+1)
    if t=='B': A[n-2][n-1]=-2          # last simple root short
    if t=='C': A[n-1][n-2]=-2          # last simple root long
    return A
def system(t,n):
    A=cartan(t,n)
    def s(j,r):
        p=sum(r[i]*A[i][j] for i in range(n)); r=list(r); r[j]-=p; return tuple(r)
    simp=[tuple(int(i==j) for i in range(n)) for j in range(n)]
    R=set(simp);S=list(simp)
    while S:
        r=S.pop()
        for j in range(n):
            x=s(j,r)
            if x not in R:R.add(x);S.append(x)
    R=sorted(R);ix={r:i for i,r in enumerate(R)}
    g=[tuple(ix[s(j,r)] for r in R) for j in range(n)]
    e=tuple(range(len(R)));W={e};S=[e]
    while S:
        w=S.pop()
        for p in g:
            x=tuple(w[i] for i in p)
            if x not in W:W.add(x);S.append(x)
    return R,W
def uni(c):
    i=0
    while i+1<len(c) and c[i]<=c[i+1]:i+=1
    return all(c[j]>=c[j+1] for j in range(i,len(c)-1))
for t,n in [('A',1),('A',2),('A',3),('A',4),('G',2),('B',2),('B',3),('C',3),('B',4),('C',4),('D',4),('F',4)]:
    R,W=system(t,n);ht=[sum(r) for r in R];H=max(ht)
    print(t,n,'|Phi+|',len(R)//2,'|W|',len(W),'H',H)
    # w ranges over the group, so w^{-1} does too; W is closed under inverse
    inv=[[i for i in range(len(R)) if ht[i]>0 and ht[w[i]]<0] for w in W]
    for k in range(2,H+2):
        for h in range(1,k+1):
            c=Counter(sum((ht[i]-h)%k==0 for i in I) for I in inv)
            c=[c[i] for i in range(max(c)+1)]
            if not uni(c) or (k,h)==(2,1) or (t in 'GF' and k==3): print('  ',(k,h),c,'unimodal' if uni(c) else 'NOT UNIMODAL')
