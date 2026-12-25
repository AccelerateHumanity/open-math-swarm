import sys
from math import comb
def rows(r,N,kind):
    # f[m][k] with m=n+(r-1)k ; associated numbers. subset: S(m,k)=k S(m-1,k)+C(m-1,r-1)S(m-r,k-1); cycle: (m-1)C(m-1,k)+(m-1)_{r-1} C(m-r,k-1)
    T={} # T[n][k]: m-1 -> n-1 ; m-r,k-1 -> n-1,k-1
    prev=[1]
    for n in range(1,N+1):
        cur=[0]*(n+1)
        for k in range(1,n+1):
            m=n+(r-1)*k
            a=prev[k] if k<=n-1 else 0; b=prev[k-1]
            c=comb(m-1,r-1)
            if kind=='S': cur[k]=k*a+c*b
            else:
                f=1
                for i in range(1,r): f*=m-i
                cur[k]=(m-1)*a+f*b
        yield n,cur; prev=cur
for kind,r0 in (('C',6),('S',7)):
    for r in list(range(r0,16))+[20,30,50]:
        bad=[];last=None
        for n,c in rows(r,120 if r<16 else 70,kind):
            if n<3: continue
            sg=[ (c[k]**2>c[k-1]*c[k+1])-(c[k]**2<c[k-1]*c[k+1]) for k in range(2,n)]
            neg=[i+2 for i,x in enumerate(sg) if x<0]
            if 0 in sg or not neg or neg[-1]-neg[0]+1!=len(neg): bad.append(n)
            last=(n,neg[0],neg[-1]) if neg else (n,)
        print(kind,r,"bad rows",bad[:10],"last interval",last,flush=True)
