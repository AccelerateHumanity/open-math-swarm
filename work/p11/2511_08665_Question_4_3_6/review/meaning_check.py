"""Independent check of the graphs in solution.lean against the paper's definition.
1. The literal sum over labellings and homomorphisms agrees with d_lambda * stabiliser (paper examples n=4,5, first Lean graphs n=8).
2. Coefficient matrices [m_lambda] X_G^{H_mu} have full rank for the Lean certificate, n=8..11 (rank mod two primes).
3. Paper examples n=4,5: full rank as drawn, not full after padding every H to n vertices."""
import re,sys,itertools,math
from collections import Counter,defaultdict
src=open(sys.argv[1]).read()
def parts(n,m=None):
    m=n if m is None else m
    if n==0: yield (); return
    for a in range(min(n,m),0,-1):
        for r in parts(n-a,a): yield (a,)+r
def comps(n,E):
    adj=[set() for _ in range(n)]
    for a,b in E: adj[a].add(b);adj[b].add(a)
    seen=set();out=[]
    for s in range(n):
        if s in seen: continue
        o=[s];seen.add(s)
        for x in o:
            for y in sorted(adj[x]):
                if y not in seen: seen.add(y);o.append(y)
        out.append(o)
    return adj,out
def types(n,E,N,A):
    """Counter type -> number of homs"""
    adj,cs=comps(n,E); tot={(0,)*N:1}
    for o in cs:
        D=defaultdict(int);img={}
        def go(i,v):
            if i==len(o): D[tuple(v)]+=1;return
            nb=[img[u] for u in adj[o[i]] if u in img]
            for w in range(N):
                if all(A[w][x] for x in nb):
                    img[o[i]]=w;v[w]+=1;go(i+1,v);v[w]-=1;del img[o[i]]
        go(0,[0]*N)
        T=defaultdict(int)
        for a,x in tot.items():
            for b,y in D.items(): T[tuple(p+q for p,q in zip(a,b))]+=x*y
        tot=T
    c=Counter()
    for a,x in tot.items(): c[tuple(sorted((z for z in a if z),reverse=True))]+=x
    return c
def row(n,E,N,A,P):
    c=types(n,E,N,A);r=[]
    for l in P:
        s=0
        if len(l)<=N:
            s=math.factorial(N-len(l))
            for m in Counter(l).values(): s*=math.factorial(m)
        r.append(c[l]*s)
    return r
def literal(n,E,N,A,P):
    pol=Counter()
    for f in itertools.product(range(N),repeat=n):
        if all(A[f[a]][f[b]] for a,b in E):
            for ph in itertools.permutations(range(N)):
                e=[0]*N
                for v in f: e[ph[v]]+=1
                pol[tuple(e)]+=1
    return [pol[l+(0,)*(N-len(l))] if len(l)<=N else 0 for l in P]
def rank(M,p):
    M=[[x%p for x in r] for r in M];k=0
    for c in range(len(M[0])):
        i=next((i for i in range(k,len(M)) if M[i][c]),None)
        if i is None: continue
        M[k],M[i]=M[i],M[k];iv=pow(M[k][c],-1,p);M[k]=[x*iv%p for x in M[k]]
        for j in range(len(M)):
            if j!=k and M[j][c]:
                t=M[j][c];M[j]=[(x-t*y)%p for x,y in zip(M[j],M[k])]
        k+=1
    return k
def mk(N,E):
    A=[[0]*N for _ in range(N)]
    for a,b in E:A[a][b]=A[b][a]=1
    return N,A
ps=(10**9+7,998244353)
ex={4:([(0,1),(1,2)],[(1,[(0,0)]),(2,[(0,0)]),(2,[(0,1)]),(3,[(0,0),(0,1)]),(4,[(0,1),(1,2)])]),
    5:([(0,1),(1,2),(2,3),(3,0)],[(1,[(0,0)]),(2,[(0,0)]),(2,[(0,1)]),(3,[(0,1)]),(3,[(0,0),(0,1)]),(4,[(0,1),(1,2)]),(5,[(0,1),(1,2),(2,3),(3,0)])])}
for n,(E,Hs) in ex.items():
    P=list(parts(n));M=[row(n,E,*mk(*h),P) for h in Hs]
    assert M==[literal(n,E,*mk(*h),P) for h in Hs]
    Q=[row(n,E,*mk(n,h[1]),P) for h in Hs]
    print("paper example n=%d: p(n)=%d rank %d, padded to n vertices rank %d; literal formula agrees"%(n,len(P),rank(M,ps[0]),rank(Q,ps[0])))
for n in (8,9,10,11):
    Es=eval(re.search(r"def E%d : List \(List ℕ\) := (.*)"%n,src).group(1).strip())
    E=[(v-1-d,v) for v in range(n) for d in Es[v]]
    P=list(parts(n));rows=[]
    for k in range(1,n+1):
        blk=re.search(r"def B%d_%d : List Row :=(.*?)\n\n"%(n,k),src,re.S).group(1)
        rows+=[(eval(a),int(m)) for a,m in re.findall(r"⟨(\[[^\]]*\]), (\d+),",blk)]
    assert sorted(tuple(r[0]) for r in rows)==sorted(P)
    M=[];lit=0
    for l,m in rows:
        N=len(l);A=[[(m>>(16*a+b))&1 for b in range(N)] for a in range(N)]
        assert all(A[a][b]==A[b][a] for a in range(N) for b in range(N))
        r=row(n,E,N,A,P)
        if N<=3 and n==8: assert r==literal(n,E,N,A,P);lit+=1
        M.append(r)
    print("Lean n=%d: edges %s, %d graphs, p(n)=%d, ranks %s, literal checks %d"%(n,E,len(rows),len(P),[rank(M,p) for p in ps],lit),flush=True)
