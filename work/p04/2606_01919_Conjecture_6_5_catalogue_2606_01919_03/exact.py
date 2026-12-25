# exact check of H_k(q) >= 0 for small k (python big ints)
import sys
def qbin_all(k):
    # rows via q-Pascal: B[j] coefficient list of [k;j]
    row=[[1]]
    for n in range(1,k+1):
        new=[]
        for j in range(n+1):
            a=row[j-1] if j>=1 else None   # [n-1;j-1]
            b=row[j] if j<=n-1 else None    # [n-1;j], shifted by q^j
            L=j*(n-j)+1
            c=[0]*L
            if a is not None:
                for i,x in enumerate(a): c[i]+=x
            if b is not None:
                for i,x in enumerate(b): c[i+j]+=x
            new.append(c)
        row=new
    return row
def H(k,row):
    D=max(2*l*(l+1)+2*l*(k-2*l) for l in range(1,k//2+1)) if k>=2 else 0
    h=[0]*(D+1)
    for l in range(1,k//2+1):
        s=2*l*(l+1)
        for i,x in enumerate(row[2*l]): h[s+i]+=x
    for l in range(1,k//4+1):
        s=l*(8*l+3)
        for i,x in enumerate(row[4*l]): h[s+i]-=x
    return h
K=int(sys.argv[1])
row=[[1]]
bad=[]
for n in range(1,K+1):
    new=[]
    for j in range(n+1):
        L=j*(n-j)+1; c=[0]*L
        if j>=1:
            for i,x in enumerate(row[j-1]): c[i]+=x
        if j<=n-1:
            for i,x in enumerate(row[j]): c[i+j]+=x
        new.append(c)
    row=new
    h=H(n,row)
    neg=[d for d,x in enumerate(h) if x<0]
    if n<=4: print(n,[(d,x) for d,x in enumerate(h) if x])
    if neg: bad.append(n)
print("k with a negative coefficient:",bad)
