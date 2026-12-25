import mpmath as mp, flint, sys
mp.mp.dps=400
N0,N1=int(sys.argv[1]),int(sys.argv[2])
for n in range(N0,N1+1):
    m=(n-1)//2
    if m<2: continue
    L=[]
    for j in range(1,m+1):
        c=mp.cos(j*mp.pi/n); L.append(mp.log(c+mp.sqrt(1+c*c)))
    C=mp.mpf(10)**250
    rows=[[1 if i==j else 0 for i in range(m)]+[int(mp.nint(C*L[j]))] for j in range(m)]
    M=flint.fmpz_mat(rows).lll()
    rels=[]
    for r in range(m):
        v=[int(M[r,i]) for i in range(m+1)]
        if abs(v[-1])<10**100 and max(abs(x) for x in v[:-1])<10**6:
            # verify
            s=sum(v[i]*L[i] for i in range(m))
            if abs(s)<mp.mpf(10)**-300: rels.append(v[:-1])
    tag = "EXPECTED" if (n%7==0 or n%30==0) else ("NEW!!" if rels else "")
    if rels or n%7==0 or n%30==0:
        print(n,len(rels),tag,[ {i+1:x for i,x in enumerate(v) if x} for v in rels][:6],flush=True)
    elif n%20==0: print(n,"none",flush=True)
