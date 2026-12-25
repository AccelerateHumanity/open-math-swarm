# Verifies the construction G(n,k): avoidance of the three patterns by independent DPs, edge count = formula.
import sys
def longest(n,adj):
    # nested
    f=[[0]*(n+2) for _ in range(n+2)]
    for d in range(1,n):
        for l in range(1,n-d+1):
            r=l+d; b=max(f[l+1][r],f[l][r-1])
            if adj[l][r]: b=max(b,1+(f[l+1][r-1] if d>=2 else 0))
            f[l][r]=b
    nest=f[1][n]
    sep=0;last=0
    for r in range(1,n+1):
        if any(adj[l][r] for l in range(last+1,r)): sep+=1;last=r
    cr=0
    for s in range(1,n):
        p=[0]*(n+1)
        for i in range(1,s+1):
            q=[0]*(n+1)
            for j in range(s+1,n+1): q[j]=max(p[j],q[j-1],p[j-1]+adj[i][j])
            p=q
        cr=max(cr,p[n])
    return nest,cr,sep
def V(n,k):
    if n<=k*k-1: return [j*(n+1)//k for j in range(1,k)]
    return [j*k for j in range(1,k-1)]+[n+1-k]
def graph(n,k,dele):
    a=k//2;b=k-1-a;vs=V(n,k)
    adj=[[0]*(n+1) for _ in range(n+1)]
    for x in range(1,n+1):
        for y in range(x+1,n+1):
            if not any(x<=v<=y for v in vs): continue
            if y-x>=k and not(x<=a or y>n-b): continue
            if dele and y-x==1 and k<=x<=n-k: continue
            adj[x][y]=1
    return adj
def U(n,k): # claimed upper bound (exact for odd k)
    N=n-k+1
    return (k-1)*n+(k-1)*(N-k)-sum(max(0,N-k*l) for l in range(1,k))
def paper(n,k):
    C=lambda m:m*(m-1)//2
    return (k-1)*n-C(2*k-1)+C(k)+(k-1)*(C(k+1)-1)
if __name__=="__main__":
    for k in range(3,9):
        mn=10**9; gap=0
        for n in range(2*k,k*k+6):
            g=graph(n,k,k%2==0); e=sum(map(sum,g)); t=longest(n,g)
            assert max(t)<=k-1,(n,k,t)
            assert e>(k-1)*n
            C=lambda m:m*(m-1)//2
            assert U(n,k)==C(n-k+1)-C(n-2*k+2)+sum(min(n-l,(k-1)*(l+1)) for l in range(1,k))
            if k%2==0: assert U(n,k)-e<=min(n-2*k+1,2*k-2) and (n<k*k-1 or U(n,k)-e==2*k-4)
            if k%2: assert e==U(n,k),(n,k,e,U(n,k))
            else: gap=max(gap,U(n,k)-e)
            if n>=k*k-1: assert U(n,k)==paper(n,k)==(k-1)*n+k*(k-1)*(k-2)//2
            else: assert U(n,k)<paper(n,k)
            mn=min(mn,e-(k-1)*n)
        print("k",k,"ok; min excess",mn,"max gap to upper bound",gap,flush=True)
    # {Cross,Sep} only: all k-1 hubs on the left, no deletions; edge count must be U(n,k) for all n>=2k
    for k in range(3,8):
        for n in range(2*k,k*k+6):
            vs=V(n,k); e=0
            adj=[[0]*(n+1) for _ in range(n+1)]
            for x in range(1,n+1):
                for y in range(x+1,n+1):
                    if any(x<=v<=y for v in vs) and (y-x<k or x<=k-1): adj[x][y]=1;e+=1
            t=longest(n,adj); ok=max(t[1:])<=k-1 and e==U(n,k)
            if not ok: print("cross-sep mismatch",n,k,t,e,U(n,k))
    print("cross-sep check done")
