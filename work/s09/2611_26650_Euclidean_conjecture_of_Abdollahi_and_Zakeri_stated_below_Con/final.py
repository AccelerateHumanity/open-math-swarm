"""Final step (N>=60): core bound from deg8_19, then a lower bound for s2, valid for all N>=60,
for every one-parameter family F0 + k K2 (or F0 + k K2 joined completely to the hub v)."""
import numpy as np, sys, math
D=sys.argv[1]; c=10-4*math.sqrt(5)
def rd(f):
    for l in open(f):
        l=l.strip(); n=ord(l[0])-63; b=''.join(format(ord(x)-63,'06b') for x in l[1:]); A=np.zeros((n,n),int);k=0
        for j in range(n):
            for i in range(j):
                A[i,j]=A[j,i]=int(b[k]);k+=1
        yield l,A
def comps(A,V):
    V=set(V);r=[]
    while V:
        s=[V.pop()];C=set(s)
        while s:
            x=s.pop()
            for y in list(V):
                if A[x,y]: V.discard(y);C.add(y);s.append(y)
        r.append(sorted(C))
    return r
print('max number of vertices in components of order >=3, deg8 class:',
  {q:max(sum(len(C) for C in comps(A,range(q)) if len(C)>2) for _,A in rd(f'{D}/deg8_{q}.g6')) for q in (16,17,18,19,20)})
def bound(A,F0,m,N0=60):
    M0=1.0-A[np.ix_(F0,F0)]; f=len(F0); s=N0-f; assert s>0 and s%2==0
    M=np.zeros((f+1,f+1)); M[:f,:f]=M0; M[f,:f]=M[:f,f]=math.sqrt(s)*m; M[f,f]=s-1
    x=np.sort(np.linalg.eigvalsh(M))[::-1][1:]; y=np.sort(np.linalg.eigvalsh(M0-np.outer(m,m)))[::-1] if f else np.zeros(0)
    t=0
    for a,b in zip(x,y):
        assert (a+1)*(b+1)>-1e-9 and abs(b+1)>=abs(a+1)-1e-9
        lo,hi=min(a,b),max(a,b)
        t+=0 if (lo<=1<=hi or lo<=-1<=hi) else min((abs(z)-1)**2 for z in (lo,hi))
    return t,sum((abs(y)-1)**2)
res=[]
for l,A in rd(f'{D}/deg8_20.g6'):
    K=[C for C in comps(A,range(20)) if len(C)==2]; F0=[v for v in range(20) if not any(v in C for C in K)]
    if len(K)<5: continue       # k>=5 is guaranteed there
    res.append((*bound(A,F0,np.ones(len(F0))),'nohub',len(F0),l))
nh=0
for l,A in rd(f'{D}/hub_20.g6'):
    for v in range(20):
        W=[x for x in range(20) if x!=v]
        if A[v].sum()<16 or max(A[np.ix_(W,W)].sum(0))>8: continue
        K=[C for C in comps(A,W) if len(C)==2 and A[v,C[0]] and A[v,C[1]]]
        if not K: continue          # not of the form needed: k'>=1 is guaranteed there
        F0=[x for x in range(20) if not any(x in C for C in K)]; m=np.array([0.0 if x==v else 1.0 for x in F0])
        nh+=1; res.append((*bound(A,F0,m),'hub',len(F0),l))
res.sort(); print(len(res),'families,',nh,'with hub; c =',c)
for r in res[:14]: print(r)
