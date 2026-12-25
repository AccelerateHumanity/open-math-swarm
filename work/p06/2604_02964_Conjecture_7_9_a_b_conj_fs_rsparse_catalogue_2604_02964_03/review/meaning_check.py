"""Checks of the meaning of Swarm.Statement (arXiv:2604.02964, Conjecture 7.9 (a),(b)).
(A) FS from Schubert polynomials against the Lean formula, all pairs in S_n, n<=6.
    The S_w with w in S_m span the monomials x^a with a_i <= m-i, so the least m for
    S_u*S_v is max(1, a_i+i over its monomials with a_i>0); coefficients are >= 0, so
    the largest a_i in the product is deg_i(S_u)+deg_i(S_v).
(B) Monte Carlo for E[FS]-2n on Av_n(231) (record sets by position of the maximum)."""
import itertools, math, random
def lean_val(w,i): return w[i] if i<len(w) else i
def is_rec(w,j): return all(lean_val(w,i)<lean_val(w,j) for i in range(j))
def lam(w,i): return sum(not is_rec(w,j) for j in range(i,len(w)+3))
def fsp(w):
    m=1
    while not all(lean_val(w,i)==i for i in range(m,len(w)+3)): m+=1
    return m
def dd(p,i):
    r={}
    for a,c in p.items():
        x,y=a[i],a[i+1]
        if x==y: continue
        s=1 if x>y else -1
        lo,hi=min(x,y),max(x,y)
        for t in range(hi-lo):
            b=a[:i]+(lo+t,hi-1-t)+a[i+2:]
            r[b]=r.get(b,0)+s*c
    return {a:c for a,c in r.items() if c}
def schubert(n):
    w0=tuple(range(n-1,-1,-1)); S={w0:{tuple(range(n-1,-1,-1)):1}}; q=[w0]
    for w in q:
        for i in range(n-1):
            if w[i]>w[i+1]:
                v=w[:i]+(w[i+1],w[i])+w[i+2:]
                if v not in S: S[v]=dd(S[w],i); q.append(v)
    return S
for n in range(1,7):
    S=schubert(n); assert len(S)==math.factorial(n)
    assert all(c>0 for p in S.values() for c in p.values())
    info={w:([max(a[i] for a in p) for i in range(n)],[lam(w,i) for i in range(n+2)],fsp(w)) for w,p in S.items()}
    bad=0
    for u,v in itertools.product(info,repeat=2):
        du,lu,fu=info[u]; dv,lv,fv=info[v]
        geo=max([1]+[du[i]+dv[i]+i+1 for i in range(n) if du[i]+dv[i]>0])
        lean=max(lu[i]+lv[i]+i for i in range(1+max(fu,fv)))
        bad+=geo!=lean
    print("A n",n,"pairs",len(info)**2,"mismatches",bad,flush=True)
def sampler(n):
    # ratios by p(k)=C_k C_{m-1-k}/C_m, inverse-cdf from both ends
    r=[1.0]+[ (j+1)/(2*(2*j-1)) for j in range(1,n+1)]  # r[j]=C_{j-1}/C_j
    def recs(m):
        R=[]
        while m>0:
            x=random.random(); lo=hi=r[m]; a=0; b=m-1  # weights at k=a, k=b
            while True:
                if x<lo: k=a; break
                x-=lo
                if a==b: k=a; break
                if x<hi: k=b; break
                x-=hi
                a+=1; b-=1
                if a>b: k=a; break
                lo*=r[m-a]/r[a]; hi=lo   # C_a C_{m-1-a}/C_m from the previous weight
            R.append(k+1); m=k
        return R[::-1]
    return recs
def FS(n,U,V):
    # last non-record position
    def f(R):
        s=set(R); m=n
        while m>1 and m in s: m-=1
        return m
    m=max(f(U),f(V)); W=sorted(set(U)|set(V)); u,v=set(U),set(V)
    best=y=2*n-len(U)-len(V)
    prev=0
    for p in W:
        y-= (p-prev-1)
        if p+1<=1+m or p<=m:
            y+=1-(p not in u)-(p not in v); best=max(best,y)
        prev=p
    return best
random.seed(1)
for n in (20,80,500,3000):
    N=400000; rec=sampler(n); s=t=0
    for _ in range(N):
        d=FS(n,rec(n),rec(n))-2*n; s+=d; t+=d*d
    print("B n",n,"mean FS-2n %.4f se %.4f"%(s/N,math.sqrt((t/N-(s/N)**2)/N)),flush=True)
