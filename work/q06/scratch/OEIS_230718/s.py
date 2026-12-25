# search sum_{i=k}^{N-1} i^n = N^n, 1<=k<=N-2, N<=NMAX, n in 4..12
NMAX=3000
for n in range(4,13):
    pre=[0]
    for i in range(1,NMAX+1): pre.append(pre[-1]+i**n)   # pre[j]=sum_{i<=j}
    for N in range(3,NMAX+1):
        t=N**n; target_lo=pre[N-1]-t  # need pre[k-1]=pre[N-1]-N^n
        if target_lo<0: continue
        # binary search
        lo,hi=0,N-2
        while lo<hi:
            mid=(lo+hi)//2
            if pre[mid]<target_lo: lo=mid+1
            else: hi=mid
        if pre[lo]==target_lo and 1<=lo+1<=N-2: print("FOUND",n,N,lo+1)
    print("done",n,flush=True)
