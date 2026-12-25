# Corteel-Lentfer signed regions test
import sys
N=int(sys.argv[1]); M=int(sys.argv[2])
def padd(a,b):
    r=[0]*max(len(a),len(b))
    for i,x in enumerate(a): r[i]+=x
    for i,x in enumerate(b): r[i]+=x
    return r
def pmul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b): r[i+j]+=x*y
    return r
qint=lambda k:[1]*k
# Stir table
St={(0,0):[1]}
for n in range(1,N+1):
    for k in range(0,n+1):
        a=St.get((n-1,k-1),[0]) if k>=1 else [0]
        b=pmul(qint(k),St[(n-1,k)]) if (k<=n-1 and k>=1) else [0]
        St[(n,k)]=padd(a,b)
fact=[[1]]
for k in range(1,N+1): fact.append(pmul(fact[-1],qint(k)))
bad=[]
for n in range(1,N+1):
    terms=[(n-k,pmul(fact[k],St[(n,k)])) for k in range(1,n+1)]
    for m in range(2,M+1):
        # u=-q^m: u^{j} -> (-1)^j q^{mj}
        L=max(len(p)+m*j for j,p in terms)
        H=[0]*L
        for j,p in terms:
            s=(-1)**j
            for i,c in enumerate(p): H[i+m*j]+=s*c
        nz=[c for c in H if c]
        reg=1+sum(1 for a,b in zip(nz,nz[1:]) if (a>0)!=(b>0))
        if reg!=min(n,m): bad.append((n,m,reg)); print("BAD",n,m,reg,flush=True)
print("done",N,M,len(bad))
