"""Independent recheck of the steps of the proof (review, part PROOF).
Counts by inclusion-exclusion: N_s(A) = product over components of the number of root colours that
propagate consistently, so large m (above the threshold M0) is reachable. All comparisons are exact."""
import itertools, sys
from math import comb
import numpy as np
rng=np.random.default_rng(7)
def inv(p):
    q=np.empty_like(p); q[p]=np.arange(len(p)); return q
def mk(n,up):
    s=dict(up)
    for (i,j),p in up.items(): s[j,i]=inv(p)
    return s
def plans(n):
    E=list(itertools.combinations(range(n),2)); out=[]
    for mask in range(1<<len(E)):
        A=[E[k] for k in range(len(E)) if mask>>k&1]
        adj={v:[] for v in range(n)}
        for i,j in A: adj[i].append(j); adj[j].append(i)
        comp={}; col={}; tree=[]; roots=[]; te=set()
        for r in range(n):
            if r in comp: continue
            comp[r]=r; col[r]=0; roots.append(r); st=[r]
            while st:
                u=st.pop()
                for v in adj[u]:
                    if v not in comp:
                        comp[v]=r; col[v]=1-col[u]; tree.append((u,v)); te.add((min(u,v),max(u,v))); st.append(v)
        out.append((A,roots,comp,tree,[e for e in A if e not in te],all(col[i]!=col[j] for i,j in A)))
    return out
PL={n:plans(n) for n in (4,5)}
def NN(pl,s,m):
    A,roots,comp,tree,extra,_=pl
    if not extra: return m**len(roots)
    val={r:np.arange(m) for r in roots}
    for u,v in tree: val[v]=s[u,v][val[u]]
    ok={}
    for i,j in extra:
        t=val[j]==s[i,j][val[i]]; r=comp[i]; ok[r]=ok[r]&t if r in ok else t
    x=1
    for r in roots: x*=int(ok[r].sum()) if r in ok else m
    return x
def II(pl,m): return m**len(pl[1]) if pl[5] else 0
def F(n,m): return sum((-1)**len(p[0])*II(p,m) for p in PL[n])
def S(n,k): return 1 if n==k==0 else 0 if n==0 or k==0 else k*S(n-1,k)+S(n-1,k-1)
def F2(n,m):
    t=0
    for k in range(n+1):
        q=S(n,k)
        for i in range(k): q*=m-2*i
        t+=q
    return t
def P(n,s,m): return sum((-1)**len(p[0])*NN(p,s,m) for p in PL[n])
def brute(n,s,m):
    return sum(all(f[j]!=s[i,j][f[i]] for i in range(n) for j in range(i)) for f in itertools.product(range(m),repeat=n))
def TD(n,s,m):
    x=np.arange(m); T=D=0
    for a,b,c in itertools.permutations(range(n),3): T=max(T,int((s[c,a][s[b,c][s[a,b]]]==x).sum()))
    for a,b,c,d in itertools.permutations(range(n),4): D=max(D,int((s[d,a][s[c,d][s[b,c][s[a,b]]]]!=x).sum()))
    return T,D
def gauge(n,s):
    t=inv(s[0,2])[s[1,2][s[0,1]]]; g=[inv(t)]+[s[0,j] for j in range(1,n)]
    return {(i,j):inv(g[j])[p[g[i]]] for (i,j),p in s.items()},t
def steps(n,s,m,full=True):
    s2,t=gauge(n,s); x=np.arange(m)
    assert all((s2[j,0]==t).all() for j in range(1,n)) and (s2[1,2]==t).all()
    T,D=TD(n,s2,m); assert (T,D)==TD(n,s,m)
    good=(t[t]==x)&(t!=x)
    for p in s2.values(): good&=(p==t)
    r=m-int(good.sum()); assert r<=(4*n*n+3)*(T+D); assert r>0 or m%2==0
    tot=0
    for p in PL[n]:
        N=NN(p,s2,m); I=II(p,m); c=len(p[1]); d=(-1)**len(p[0])*(N-I); tot+=d
        assert abs(N-I)*m<=n*r*m**c
        assert m*d<=m**(n-4)*(T*m+n*r)
        if not p[4]: assert d==0
    assert tot==P(n,s,m)-F(n,m)
    if m>2**comb(n,2)*(1+n*(4*n*n+3)): assert tot<0 if r else tot==0
    return T,D,r,tot
def near(n,m,k):
    base=np.arange(m); base[:m-m%2]^=1
    h=rng.permutation(m); base=h[base[inv(h)]]
    up={}
    for e in itertools.combinations(range(n),2):
        p=base.copy()
        for _ in range(int(rng.integers(0,k+1))):
            a,b=rng.integers(0,m,2); p[a],p[b]=p[b],p[a]
        up[e]=p
    # hide the involution by a random regauging
    g=[rng.permutation(m) for _ in range(n)]
    return mk(n,{(i,j):g[j][p[inv(g[i])]] for (i,j),p in up.items()})
rnd=lambda n,m:mk(n,{e:rng.permutation(m) for e in itertools.combinations(range(n),2)})
for n in (4,5):
    for m in range(60): assert F(n,m)==F2(n,m)
for n,m in [(4,3),(4,5),(4,6),(5,3),(5,4)]:
    for _ in range(8):
        s=rnd(n,m); assert P(n,s,m)==brute(n,s,m)
print("F formula, inclusion-exclusion vs brute force: ok",flush=True)
c=0
for n,ms,k in [(4,range(2,40),150),(5,range(2,30),6)]:
    for m in ms:
        for q in range(k): steps(n,rnd(n,m) if q%3==0 else near(n,m,q%4),m); c+=1
print("all step inequalities hold on",c,"covers",flush=True)
M=64*(1+4*67)
for m in (M+1,M+2):
    res=[steps(4,s,m) for s in [near(4,m,k) for k in (0,0,1,1,2,3,5,50)]+[rnd(4,m)]]
    print("n=4 m=",m,"(T,D,r,P-F):",res,flush=True)
M=1024*(1+5*103)
for m in (M+1,M+2):
    print("n=5 m=",m,[steps(5,near(5,m,k),m) for k in (0,1)],flush=True)
# exhaustive K_4: s_0j = id, remaining three permutations, s_12 up to conjugacy
for m in (2,3,4,5):
    Pm=[np.array(p) for p in itertools.permutations(range(m))]; 
    def orb(p):
        seen=set(); o=[]
        for a in range(m):
            if a in seen: continue
            z=[a]; b=int(p[a])
            while b!=a: z.append(b); b=int(p[b])
            seen|=set(z); o.append(z)
        return o
    reps={}
    for p in Pm: reps.setdefault(tuple(sorted(len(o) for o in orb(p))),p)
    ident=np.arange(m); best=0
    R=np.arange(m)
    for p in reps.values():
        for q in Pm:
            # colourings f0,f1,f2,f3; q=s13
            for r in Pm:
                G=np.ones((m,)*4,bool)
                G[R,R,:,:]=0;G[R,:,R,:]=0;G[R,:,:,R]=0;G[:,R,p,:]=0;G[:,R,:,q]=0;G[:,:,R,r]=0
                best=max(best,int(G.sum()))
    print("K4 exhaustive m=",m,"max",best,"F",F(4,m),"diff",best-F(4,m),flush=True)
