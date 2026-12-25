"""Independent recheck of the steps of the proof (own code, exact arithmetic).
A: every labelled preorder on n<=4 points and random ones on 5: from the Moebius function, expand Mbar exactly and
   compare with the closed form (Step 1), test (S,A)-sum formula (Step 3) and the duality.
B: Core inequality dim K_j <= h_j <= dim P_j for ARBITRARY linear forms over F_2 and F_3 (all eta enumerated).
C: matching lemma for all bipartite graphs with |L|<=3,|R|<=4 (L<=2 for R=5).
D: looks for the paper's running example among 5-point preorders through its printed M-triangle."""
import itertools as I, random, sys
from math import comb
from collections import defaultdict as DD
random.seed(82026)
pc=lambda x:bin(x).count('1')
def padd(a,b,s=1):
    for k,v in b.items():
        a[k]=a.get(k,0)+s*v
        if a[k]==0: del a[k]
    return a
def pmul(a,b):
    r={}
    for (i,j),v in a.items():
        for (k,l),w in b.items():
            r[i+k,j+l]=r.get((i+k,j+l),0)+v*w
    return {k:v for k,v in r.items() if v}
def ppow(a,n):
    r={(0,0):1}
    for _ in range(n): r=pmul(r,a)
    return r
def ideals(n,le): return [J for J in range(1<<n) if all(J>>a&1 for b in range(n) if J>>b&1 for a in range(n) if le[a][b])]
def points(n,Is):
    out=[]
    def rec(a,left):
        if len(a)==n:
            if all(sum(a[e] for e in range(n) if J>>e&1)<=pc(J) for J in Is): out.append(tuple(a))
            return
        for v in range(left+1): rec(a+[v],left-v)
    rec([],n); return out
def mtri(P):
    P=sorted(P,key=sum); co=DD(int)
    for a in P:
        up=[b for b in P if all(x<=y for x,y in zip(a,b))]; mu={}
        for b in up:
            mu[b]=1 if a==b else -sum(v for c,v in mu.items() if all(x<=y for x,y in zip(c,b)))
            co[sum(a),sum(b)]+=mu[b]
    return {k:v for k,v in co.items() if v}
D1={(0,0):1,(1,1):-1}; oy={(0,0):1,(0,1):-1}; yx={(1,1):1,(0,1):-1}
Dp=[ppow(D1,k) for k in range(7)]; Yp=[ppow(oy,k) for k in range(7)]; Zp=[ppow(yx,k) for k in range(7)]
stat=DD(int); bad=DD(int)
def test(n,le):
    Is=ideals(n,le); P=points(n,Is); M=mtri(P); stat['pre%d'%n]+=1
    B={}
    for (i,j),v in M.items(): padd(B,{k:v*w for k,w in pmul(Yp[i],Dp[j-i]).items()})   # x^i y^j -> (1-y)^i (1-xy)^(j-i)
    C={}
    for b in P:
        s=sum(1 for t in b if t); padd(C,pmul(Yp[sum(b)-s],Zp[s]))
    if B!=C: bad['closed']+=1
    if any(i>n or j>n for i,j in B) or {(n-i,n-j):v for (i,j),v in B.items()}!={(j,i):v for (i,j),v in B.items()}: bad['dual']+=1
    F=DD(int)
    for S in range(1<<n):
        for A in range(1<<n):
            if all(pc(S&J)+pc(A&J)<=pc(J) for J in Is): F[pc(S),pc(A)]+=1
    G=DD(int)
    for b in P:
        s=sum(1 for t in b if t); m=sum(b)
        for k in range(n-m+1): G[s,m-s+k]+=comb(n-m,k)
    if {k:v for k,v in F.items() if v}!=dict(G): bad['F']+=1
    return P,M
def closure(n,r):
    for k in range(n):
        for i in range(n):
            for j in range(n): r[i][j]=r[i][j] or (r[i][k] and r[k][j])
    return r
for n in range(5):
    prs=[(i,j) for i in range(n) for j in range(n) if i!=j]
    for m in range(1<<len(prs)):
        r=[[i==j for j in range(n)] for i in range(n)]
        for t,(i,j) in enumerate(prs):
            if m>>t&1: r[i][j]=True
        q=closure(n,[x[:] for x in r])
        if q==r: test(n,r)
seen=set()
target=[[-1],[11,-43],None]
while stat['pre5']<250:
    n=5; q=random.random()*.35; r=closure(n,[[i==j or random.random()<q for j in range(n)] for i in range(n)])
    key=min(tuple(r[p[i]][p[j]] for i in range(n) for j in range(n)) for p in I.permutations(range(n)))
    if key in seen: 
        stat['dup']+=1
        if stat['dup']>20000: break
        continue
    seen.add(key)
    P,M=test(n,r)
    if len(P)==92 and M.get((0,5))==-1 and M.get((5,5))==18:
        print('92 points, 18 maximal; rows (y-degree 5..0):',[[M.get((i,j),0) for i in range(6)] for j in range(5,-1,-1)])
print(dict(stat),'bad',dict(bad)); sys.stdout.flush()

def rank(rows,p):
    piv={}
    for r in rows:
        r=[x%p for x in r]
        for c in range(len(r)):
            if r[c]:
                if c in piv: f=r[c]; r=[(x-f*y)%p for x,y in zip(r,piv[c])]
                else:
                    iv=pow(r[c],-1,p); piv[c]=[x*iv%p for x in r]; break
    return len(piv)
def monos(d,j): return [c for c in I.product(range(j+1),repeat=d) if sum(c)==j]
def core(p,d,forms):
    n=len(forms); V=[e for e in I.product(range(p),repeat=d) if any(e)]
    z=[sum(1<<k for k,l in enumerate(forms) if sum(a*b for a,b in zip(l,e))%p) for e in V]  # nonvanishing sets
    full=(1<<n)-1
    good=[Y for Y in range(1<<n) if all(w&~Y&full for w in z)]
    f=[0]*(n+1)
    for Y in good:f[pc(Y)]+=1
    # sum f_k z^k(1-z)^(n-k) = (1-z)^d H
    g=[0]*(n+1)
    for k in range(n+1):
        for i in range(n-k+1): g[k+i]+=f[k]*comb(n-k,i)*(-1)**i
    for _ in range(d):
        for i in range(1,n+1): g[i]+=g[i-1]
    # g is H as a power series truncated; polynomial of degree <= n-d
    for j in range(n+1):
        ms=monos(d,j); ix={c:i for i,c in enumerate(ms)}
        rows=[]
        for Y in good:
            if pc(Y)!=j: continue
            pol={(0,)*d:1}
            for k in range(n):
                if Y>>k&1:
                    q={}
                    for c,v in pol.items():
                        for s in range(d):
                            if forms[k][s]:
                                cc=c[:s]+(c[s]+1,)+c[s+1:]; q[cc]=(q.get(cc,0)+v*forms[k][s])%p
                    pol=q
            r=[0]*len(ms)
            for c,v in pol.items(): r[ix[c]]=v
            rows.append(r)
        dP=rank(rows,p)
        cond=[]
        for e,w in zip(V,z):
            m=pc(w); eq=DD(lambda:[0]*len(ms))
            for c in ms:
                for a in I.product(*[range(t+1) for t in c]):   # t^|a| part
                    if sum(a)>=m:
                        v=1
                        for t,aa,ee in zip(c,a,e): v=v*comb(t,aa)*pow(ee,aa)%p
                        if v: eq[tuple(t-aa for t,aa in zip(c,a)),sum(a)][ix[c]]=v
            cond+=eq.values()
        dK=len(ms)-rank(cond,p)
        stat['core']+=1
        if dK<dP: stat['strict']+=1
        if not dK<=g[j]<=dP: bad['core']+=1; print('CORE FAIL',p,d,forms,j,dK,g[j],dP)
for t in range(400):
    p=random.choice([2,3]); d=random.randint(0,3); n=random.randint(0,5)
    core(p,d,[tuple(random.randrange(p) for _ in range(d)) for _ in range(n)])
def graph(d,m,N):
    NT=[0]*(1<<d)
    for T in range(1,1<<d): s=(T&-T).bit_length()-1; NT[T]=NT[T&(T-1)]|N[s]
    f=[0]*(m+1)
    for A in range(1<<m):
        # direct matching test by injections, not by Hall
        if any(all(N[s]>>x&1 and not A>>x&1 for s,x in enumerate(inj)) for inj in I.permutations(range(m),d)): f[pc(A)]+=1
    h=[0]*(2*m+2)
    for c in I.product(range(m+1),repeat=d):
        if all(sum(c[s] for s in range(d) if T>>s&1)+pc(T)<=pc(NT[T]) for T in range(1<<d)): h[sum(c)]+=1
    g=[sum(h[j]*comb(m-d-j,k-j) for j in range(k+1) if m-d-j>=k-j) for k in range(m+1)]
    stat['graph']+=1
    if f!=g: bad['graph']+=1
for m in range(6):
    for d in range(4 if m<5 else 3):
        for N in I.combinations_with_replacement(range(1<<m),d): graph(d,m,N)
print(dict(stat),'bad',dict(bad))
