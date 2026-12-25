from moon import analyse,moons
from collections import defaultdict
for lam in [(5,4,1,1,1),(5,2,2,2,1)]:
    S=defaultdict(list)
    for M in sorted(moons(lam)):
        N,r=analyse(M,[]);S[N,tuple(sorted(r[0].items()))].append(M)
    print(lam,len(S),[(len(v),v[:2]) for v in S.values()]);print(list(S)[0])
# direct nu-Tamari: paths with rotations (Preville-Ratelle--Viennot), no use of moon.py
def nutam(nu):
    # path as string; horiz distance from point to nu
    n=nu.count('N');e=nu.count('E')
    mx=[0]*(n+1);x=y=0
    for s in nu:
        if s=='N':y+=1
        else:x+=1
        mx[y]=x
    P=[]
    def g(w,x,y):
        if x==e and y==n:P.append(w);return
        if y<n:g(w+'N',x,y+1)
        if x<mx[y]:g(w+'E',x+1,y)
    g('',0,0);ix={p:i for i,p in enumerate(P)};up=[[] for _ in P]
    for p in P:
        pts=[(0,0)]
        for s in p:pts.append((pts[-1][0]+(s=='E'),pts[-1][1]+(s=='N')))
        h=[mx[y]-x for x,y in pts]
        for i in range(1,len(p)):
            if p[i-1]=='E' and p[i]=='N':
                j=next(j for j in range(i+1,len(pts)) if h[j]==h[i])
                up[ix[p]].append(ix[p[:i-1]+p[i:j]+'E'+p[j:]])
    return P,up
def row_orbits(P,up):
    n=len(P);ge=[None]*n
    def G(i):
        if ge[i] is None:
            s={i}
            for j in up[i]:s|=G(j)
            ge[i]=frozenset(s)
        return ge[i]
    for i in range(n):G(i)
    le=[set() for _ in range(n)]
    for i in range(n):
        for j in ge[i]:le[j].add(i)
    down=[[] for _ in range(n)]
    for i in range(n):
        for j in up[i]:down[j].append(i)
    def lab(y,x):
        s=le[x]-le[y];m=[j for j in s if not any(k!=j and j in ge[k] for k in s)];assert len(m)==1;return m[0]
    D=[frozenset(lab(y,x) for y in down[x]) for x in range(n)];U={frozenset(lab(x,y) for y in up[x]):x for x in range(n)};assert len(U)==n
    seen=set();res=defaultdict(int)
    for x in range(n):
        if x in seen:continue
        c=s=0
        while x not in seen:seen.add(x);c+=1;s+=len(D[x]);x=U[D[x]]
        res[c,s]+=1
    return n,sorted(res.items())
for lam in [(5,4,1,1,1),(5,2,2,2,1)]:
    # shape above nu, rows top to bottom lam: nu = N at x=... bottom row smallest
    l=sorted(lam);nu='N';prev=0
    for t in l:nu+='E'*(t-prev)+'N';prev=t
    print(nu,row_orbits(*nutam(nu)))
