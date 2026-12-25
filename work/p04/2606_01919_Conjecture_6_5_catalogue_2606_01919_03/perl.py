# test per-l domination candidates: E_l = q^{8l^2+3l}(q^l-1)[k;4l] (A_{2l}-B_l), O_m = q^{2m(m+1)}[k;2m]
import sys
def rows(K):
    row=[[1]]; out={0:row}
    for n in range(1,K+1):
        new=[]
        for j in range(n+1):
            c=[0]*(j*(n-j)+1)
            if j>=1:
                for i,x in enumerate(row[j-1]): c[i]+=x
            if j<=n-1:
                for i,x in enumerate(row[j]): c[i+j]+=x
            new.append(c)
        row=new; out[n]=row
    return out
K=int(sys.argv[1]); R=rows(K)
def shifted(p,s,D):
    v=[0]*D
    for i,x in enumerate(p):
        if s+i<D: v[s+i]+=x
    return v
for k in range(19,K+1):
    row=R[k]; D=k*k//2+k+5
    O={m:shifted(row[2*m],2*m*(m+1),D) for m in range(1,k//2+1) if m%2}
    worst=[]
    for l in range(1,k//4+1):
        a=shifted(row[4*l],8*l*l+4*l,D); b=shifted(row[4*l],8*l*l+3*l,D)
        lo=O.get(2*l-1,[0]*D); hi=O.get(2*l+1,[0]*D)
        # test: b-a <= lo/2+hi/2 ? and b-a <= lo+hi
        r1=max(((b[d]-a[d])/(lo[d]+hi[d]) if lo[d]+hi[d]>0 else (float('inf') if b[d]>a[d] else 0)) for d in range(D))
        worst.append(round(r1,3))
    print(k,worst)
