"""Tests (random posets, all labelings with top label at y):
 A: tangled with L(x0)=n,L(y)=n-1  <=> swapped labeling (y=n,x0=n-1) has final position x0
 B: Pr(final=x0 | L(x0)=k) nonincreasing in k ; C: pointwise adjacent-swap monotonicity ; D: Pr(k=n-1)<=avg"""
import itertools,random,sys
def rp(n,p):
    ab=[[False]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+1,n):
            if random.random()<p: ab[i][j]=True
    for k in range(n):
        for i in range(n):
            for j in range(n):
                if ab[i][k] and ab[k][j]: ab[i][j]=True
    return [[j for j in range(n) if ab[i][j]] for i in range(n)]
def prom(up,L,n):
    L=list(L);v=L.index(1);
    while up[v]:
        w=min(up[v],key=lambda u:L[u]); L[v],L[w]=L[w],L[v]; v=w
    return [n if a==1 else a-1 for a in L]
def fin(up,L,n):
    for _ in range(n-1): L=prom(up,L,n)
    return L.index(1)
def natural(up,L): return all(L[i]<L[j] for i in range(len(L)) for j in up[i])
random.seed(int(sys.argv[1])); bad=dict(A=0,B=0,C=0,D=0); tot=0
for t in range(int(sys.argv[2])):
    n=random.choice([4,5,6,6,7] if t%8==0 else [4,5,6]); up=rp(n,random.choice([.2,.3,.4,.5]))
    dn=[[i for i in range(n) if j in up[i]] for j in range(n)]
    for y in range(n):
        ms=[m for m in dn[y] if not dn[m]]
        if len(ms)<2: continue
        tot+=1; res={}
        oth=[i for i in range(n) if i!=y]
        for s in itertools.permutations(range(1,n)):
            L=[0]*n; L[y]=n
            for i,a in zip(oth,s): L[i]=a
            res[tuple(L)]=fin(up,L,n)
        for x in ms:
            cnt=[0]*(n+1)
            for L,f in res.items():
                if f==x: cnt[L[x]]+=1
                k=L[x]
                if k<n-1 or 1:
                    if k==n-1:
                        M=list(L);M[x]=n;M[y]=n-1
                        for _ in range(n-2): M=prom(up,M,n)
                        if (not natural(up,M))!=(f==x): bad['A']+=1
                    if k>1 and f==x:
                        M=list(L);w=M.index(k-1);M[w]=k;M[x]=k-1
                        if res[tuple(M)]!=x:
                            bad['C']+=1
                            if bad['C']<3: print('C',up,L,x,w)
            c=cnt[1:n]
            if any(c[i]<c[i+1] for i in range(n-2)):
                bad['B']+=1
                if bad['B']<4: print('B',up,y,x,c)
            if c[-1]*(n-1)>sum(c): bad['D']+=1; print('D',up,y,x,c)
print(tot,bad)
