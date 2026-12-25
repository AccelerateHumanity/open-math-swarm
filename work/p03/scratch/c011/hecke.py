# injective fully supported homs of 0-Hecke monoids X_r -> Y_n; list disconnected, non-invariant, non-decorated ones
import sys,itertools
def cox(t,n):
    m=[[2]*n for _ in range(n)]
    for i in range(n):m[i][i]=1
    def e(i,j,v):m[i][j]=m[j][i]=v
    if t in'AB':
        for i in range(n-1):e(i,i+1,3)
        if t=='B' and n>1:e(n-2,n-1,4)
    if t=='D':
        for i in range(n-2):e(i,i+1,3)
        if n>2:e(n-3,n-1,3)
    return m
class W:
    def __init__(s,t,n):
        s.t,s.n=t,n;s.m=cox(t,n);s.e=tuple(range(n+1)) if t=='A' else tuple(range(1,n+1));s.c={}
    def up(s,w,j):
        t,n=s.t,s.n
        if t=='A' or j<n-1:
            if w[j]<w[j+1]:return w[:j]+(w[j+1],w[j])+w[j+2:]
        elif t=='B':
            if w[-1]>0:return w[:-1]+(-w[-1],)   # convention: descents; increasing->longer, last positive -> negative
        else:
            if w[-2]+w[-1]>0:return w[:-2]+(-w[-1],-w[-2])
        return None
    def act(s,w,J):
        k=(w,J);r=s.c.get(k)
        if r is None:
            r=w;ch=True
            while ch:
                ch=False
                for j in range(s.n):
                    if J>>j&1:
                        u=s.up(r,j)
                        if u:r=u;ch=True
            s.c[k]=r
        return r
# for B/D use e with ordering so that s_j lengthens: positions a_1<..<a_n fails with sign flip; use e=(-n..-1)->(.. )
def fix(g):
    if g.t!='A':
        g.e=tuple(range(-g.n,0))
        def up(w,j,n=g.n,t=g.t):
            if j<n-1:
                if w[j]<w[j+1]:return w[:j]+(w[j+1],w[j])+w[j+2:]
            elif t=='B':
                if w[-1]<0:return w[:-1]+(-w[-1],)
            else:
                if w[-2]+w[-1]<0:return w[:-2]+(-w[-1],-w[-2])
            return None
        g.up=up
    return g
def comps(m,J):
    n=len(m);L=[];left=J
    while left:
        c=left&-left
        while True:
            d=c
            for i in range(n):
                if left>>i&1 and any(c>>j&1 and m[i][j]>2 for j in range(n)):d|=1<<i
            if d==c:break
            c=d
        L.append(c);left&=~c
    return L
def aut(t,n):
    if t=='A':return list(range(n))[::-1]
    if t=='D':return list(range(n-2))+[n-1,n-2]
def mp(J,s):return sum(1<<s[i] for i in range(len(s)) if J>>i&1)
def show(J):return ''.join(str(i+1) for i in range(12) if J>>i&1)
def run(X,r,Y,n):
    g=fix(W(Y,n));m=g.m;full=(1<<n)-1;S=range(1,1<<n);mu={}
    for J in S:
        for K in S:
            if J!=K:
                top=g.act(g.e,J|K);w=g.e;k=0
                while w!=top:w=g.act(w,(J,K)[k%2]);k+=1
                mu[J,K]=k
    ok={(J,K):v for (J,K),v in mu.items() if mu[K,J]==v}
    # orthogonal/commuting: v==2 ; nested gives 1
    mx=cox(X,r);src=fix(W(X,r));nb={}
    for (J,K),v in ok.items():nb.setdefault((J,v),set()).add(K)
    res=[]
    def rec(T):
        i=len(T)
        if i==r:
            u=0
            for J in T:u|=J
            if u==full:res.append(tuple(T))
            return
        if i==0:C=S
        else:
            C=None
            for j in range(i):
                s=nb.get((T[j],mx[i][j]),set());C=s if C is None else C&s
        for J in C:rec(T+[J])
    rec([])
    def inj(T):
        im={src.e:g.e};fr=[src.e];seen={g.e}
        while fr:
            nf=[]
            for w in fr:
                for i in range(r):
                    u=src.up(w,i)
                    if u and u not in im:
                        z=g.act(im[w],T[i])
                        if z in seen:return False
                        seen.add(z);im[u]=z;nf.append(u)
            fr=nf
        return True
    def decorated(T):
        opts=[]
        for i,J in enumerate(T):
            o=full
            for j,K in enumerate(T):
                if j!=i:o&=K
            cs=[c for c in comps(m,J) if c&~o==0]
            opts.append([sum(q) for k in range(len(cs)+1) for q in itertools.combinations(cs,k)])
        for K in itertools.product(*opts):
            if any(K):
                T2=tuple(a&~b for a,b in zip(T,K))
                if all(T2) and all(ok.get((T2[i],T2[j]))==mx[i][j] for i in range(r) for j in range(i)):
                    if all(not K[i] or not K[j] or (K[i]!=K[j] and False) or mu.get((K[i],K[j]),1)==2 and K[i]&K[j]==0 for i in range(r) for j in range(i)):return True
        return False
    s=aut(Y,n);I=[T for T in res if inj(T)];out=set();con=0
    auts=[s] if s else []
    if Y=='D' and n==4:auts=[[a[0],1,a[1],a[2]] for a in itertools.permutations([0,2,3]) if a!=(0,2,3)]
    sx=aut(X,r)
    for T in I:
        if all(len(comps(m,J))==1 for J in T):con+=1;continue
        if any(all(mp(J,a)==J for J in T) for a in auts):continue
        if decorated(T):continue
        orb=[T]+[tuple(mp(J,a) for J in T) for a in auts]
        if sx:orb+=[tuple(o[sx[i]] for i in range(r)) for o in orb]
        out.add(min(orb))
    print(X,r,'->',Y,n,'| locally inj',len(res),'inj',len(I),'connected',con,'| unexplained disconnected',len(out),[' '.join(map(show,T)) for T in sorted(out)[:12]],flush=True)
R=int(sys.argv[1])
for n in range(2,R+1):
    for Y in 'ABD':
        if Y=='D' and n<4:continue
        for X,r in [('A',2),('B',2),('A',3),('B',3),('A',4),('B',4),('D',4),('A',5)]:
            if r<=n:run(X,r,Y,n)
