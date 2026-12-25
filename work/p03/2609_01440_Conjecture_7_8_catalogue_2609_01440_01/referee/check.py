"""Independent referee check of Conj. 7.8 (arXiv:2609.01440).
Works only from the Okada relations and the labelled diagram monoid (min-label product).
E_D := product of E_i along a shortest word of D. The scalar lambda(i,D) in E_i E_D = lambda E_{A_i D}
is not taken from Thm 6.13: it is solved from the relations by rewriting words (see scal()).
usage: check.py N  [points]"""
import sys,random
sys.setrecursionlimit(10**6)
N=int(sys.argv[1]); pts=int(sys.argv[2]) if len(sys.argv)>2 else 2
P=(1<<31)-1
def mul(i,D):   # A_i * D; D tuple over nodes 0..N-1 left, N..2N-1 right, entries (partner,label)
    D=list(D); a,b=i-1,i
    (p,k),(q,l)=D[a],D[b]
    if p!=b:
        m=min(k,l); D[p]=(q,m); D[q]=(p,m)
    D[a]=(b,i);D[b]=(a,i); return tuple(D)
ident=tuple((j+N,j+1) for j in range(N))+tuple((j,j+1) for j in range(N))
num={ident:0}; word=[()]; order=[ident]
for D in order:
    for i in range(1,N):
        E=mul(i,D)
        if E not in num: num[E]=len(order); order.append(E); word.append((i,)+word[num[D]])
M=len(order); L=[len(w) for w in word]
import math; assert M==math.factorial(N)
nxt=[[0]*M]+[[num[mul(i,D)] for D in order] for i in range(1,N)]
# scal(i,d): exponent dict (x-index +, y-index -) of lambda(i,d), from the relations only
memo={}
def add(*ds):
    r={}
    for d in ds:
        for k,v in d.items():
            r[k]=r.get(k,0)+v
            if r[k]==0: del r[k]
    return r
def neg(d): return {k:-v for k,v in d.items()}
def scal(i,d):
    """E_i E_d = lambda E_{i.d}. Length-raising: 1 (paper Prop 6.2). Otherwise write E_d = E_j E_e, e shorter, and
    use j=i: x_i; |i-j|>1: commute; j=i-1 / i+1 : expand once more with the sandwich relation."""
    key=(i,d)
    if key in memo: return memo[key]
    t=nxt[i][d]
    if L[t]==L[d]+1: r={}
    else:
        r=None
        desc=[(j,e) for j in range(1,N) for e in pre[j].get(d,())]
        for j,e in desc:
            if j==i: r={i:1};break
        if r is None:
            for j,e in desc:
                if abs(i-j)>1:           # E_iE_jE_e = E_j E_i E_e
                    u=nxt[i][e]; r=add(scal(i,e),scal(j,u)); break
        if r is None:
            for j,e in desc:             # E_i E_{i-1} E_i E_f = y_{i-1} E_i E_f
                if j==i-1:
                    for f in pre[i].get(e,()): r=add({-(i-1):1},scal(i,f)); break
                if r is not None: break
        if r is None:                    # other cases: E_iE_jE_e, with |j-i|=1: search deeper through a word
            r=deep(i,d)
    memo[key]=r; return r
pre=[{} for _ in range(N)]
for j in range(1,N):
    for e in range(M):
        t=nxt[j][e]
        if L[t]==L[e]+1: pre[j].setdefault(t,[]).append(e)
def deep(i,d):
    # commutation class + relations on the word (i,)+w for any reduced word w of d, by BFS over words
    start=(i,)+word[d]; seen={start:{}}; q=[start]; target=L[nxt[i][d]]
    for w in q:
        c=seen[w]
        if len(w)==target: return c
        for k in range(len(w)-1):
            cand=[]
            a,b=w[k],w[k+1]
            if a==b: cand.append((w[:k]+w[k+1:],{a:1}))
            elif abs(a-b)>1: cand.append((w[:k]+(b,a)+w[k+2:],{}))
            elif k+2<len(w) and w[k+2]==a and b==a-1: cand.append((w[:k]+w[k+2:],{-b:1}))
            for z,dc in cand:
                if len(z)<len(w): return finish(z,add(c,dc),target)
                if z not in seen: seen[z]=add(c,dc); q.append(z)
    raise Exception('stuck')
def finish(z,c,target):
    # evaluate word z right to left with scal
    d=0;r=c
    for i in reversed(z): r=add(r,scal(i,d)); d=nxt[i][d]
    return r
# half diagrams
def left(D): return tuple((-1,l) if p>=N else (p,l) for p,l in D[:N])
def plab(h): return tuple(sorted(l for p,l in h if p<0))
cells={}
for D in order: cells.setdefault(plab(left(D)),{}).setdefault(left(D),None)
def full(h): # (H|H)
    a=[(j+N,l) if p<0 else (p,l) for j,(p,l) in enumerate(h)]
    return num[tuple(a)+tuple((j,l) if p<0 else (p+N,l) for j,(p,l) in enumerate(h))]
def phi(S,H,K):
    d=full(K); c={}
    for i in reversed(word[full(H)]): c=add(c,scal(i,d)); d=nxt[i][d]
    h=left(order[d])
    if plab(h)!=S: return None
    assert h==H; assert all(v>0 for v in c.values()); return c
def words(n): return [''] if n==0 else ['1'+w for w in words(n-1)]+(['2'+w for w in words(n-2)] if n>1 else [])
rk=lambda w:sum(map(int,w))
def covers_down(w):
    r=[]                      # definition 7.6: v=2^k u,w=2^k 1u  or v=2^k 1u, w=2^{k+1}u
    k=0
    while k<len(w) and w[k]=='2': k+=1
    if k<len(w): r.append((w[:k]+w[k+1:],w[k+1:]))
    for j in range(k): r.append(('2'*j+'1'+w[j+1:],w[j+1:]))
    return r
def dt(A):
    A=[r[:] for r in A];d=1
    for i in range(len(A)):
        j=next((j for j in range(i,len(A)) if A[j][i]%P),None)
        if j is None: return 0
        if j!=i: A[i],A[j]=A[j],A[i]; d=-d
        d=d*A[i][i]%P; q=pow(A[i][i],-1,P)
        for j in range(i+1,len(A)):
            f=A[j][i]*q%P
            if f: A[j]=[(a-f*b)%P for a,b in zip(A[j],A[i])]
    return d%P
def sw(w,x,y):
    if w=='': return 1
    k=len(w)-len(w.lstrip('1'))
    if k==len(w):
        return dt([[x[i] if i==j else y[i] if j==i+1 else 1 if j==i-1 else 0 for j in range(1,k+1)] for i in range(1,k+1)])
    v=w[k+1:];r=rk(v); n=k+1
    A=[[0]*n for _ in range(n)]
    for i in range(n):
        A[i][i]=y[1+r] if i==0 else x[i+2+r]
        if i+1<n: A[i][i+1]=x[1+r]*y[2+r]%P if i==0 else y[i+2+r]
        if i: A[i][i-1]=1
    return dt(A)*sw(v,x,y)%P
def rhs(w,x,y):
    from functools import lru_cache
    @lru_cache(None)
    def dim(w): return 1 if w=='' else sum(dim(v) for v,_ in covers_down(w))
    @lru_cache(None)
    def R(w):
        r=1
        for v,u in covers_down(w) if w else ():
            g=sw(v,x,y)*pow(sw(u,x,y),-1,P)%P; r=r*R(v)*pow(g,dim(v),P)%P
        return r
    return R(w),dim(w)
random.seed(777)
par=[([0]+[random.randrange(1,P) for _ in range(N+3)],[0]+[random.randrange(1,P) for _ in range(N+3)]) for _ in range(pts)]
allok=True;mx=0
for w in words(N):
    S=tuple(sorted(rk(w[i:]) for i in range(len(w)) if w[i]=='1'))
    B=list(cells[S]); mx=max(mx,len(B))
    G=[[phi(S,H,K) for K in B] for H in B]
    assert all(G[i][j]==G[j][i] for i in range(len(B)) for j in range(i))
    for x,y in par:
        def ev(c):
            if c is None: return 0
            r=1
            for k,v in c.items(): r=r*pow(x[k] if k>0 else y[-k],v,P)%P
            return r
        r,dm=rhs(w,x,y); ok=dm==len(B) and dt([[ev(c) for c in row] for row in G])==r
        allok&=ok
        if not ok: print('FAIL',w)
    if N==5 and w=='212': print('212 Gram entries',sorted(str(c) for r in G for c in r))
print('N',N,'diagrams',M,'words',len(words(N)),'maxdim',mx,'all determinants agree:',allok)
