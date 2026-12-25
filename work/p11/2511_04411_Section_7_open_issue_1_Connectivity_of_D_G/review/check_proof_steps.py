# Independent brute-force check (pure Python, no GAP): D*(G) on ALL subgroups, straight from the
# definition, for permutation groups; plus Steps 1 and 2 of the proof (which hold for every G).
import random, sys, time
from collections import Counter
sys.setrecursionlimit(10000)
def mul(a,b): return tuple(b[i] for i in a)
def gen(gs, cap):
    e=tuple(range(len(gs[0]))); S={e}; L=[e]
    for x in L:
        for g in gs:
            y=mul(x,g)
            if y not in S:
                S.add(y); L.append(y)
                if len(L)>cap: return None
    return L
def analyse(L, maxsub):
    n=len(L); ix={x:i for i,x in enumerate(L)}
    T=[[ix[mul(a,b)] for b in L] for a in L]; inv=[r.index(0) for r in T]
    def elems(m): return [i for i in range(n) if m>>i&1]
    def closure(m, g):          # <subgroup m, g>
        el=elems(m); gens=[g]; S=m; out=list(el); reps=[0]
        for r in reps:          # cosets m*r
            for s in el_g(el,g):
                y=T[r][s]
                if not S>>y&1:
                    reps.append(y)
                    for h in el:
                        z=T[h][y]; S|=1<<z
        return S
    def el_g(el,g): return el+[g]
    cyc=set()
    for g in range(1,n):
        m=1; x=g
        while x: m|=1<<x; x=T[x][g]
        cyc.add((m,g))
    d={}
    for m,g in cyc: d.setdefault(m,g)
    subs={1}|set(d); Q=list(d)
    while Q:
        m=Q.pop()
        for c,g in d.items():
            if m>>g&1: continue
            s=closure(m,g)
            if s not in subs:
                subs.add(s); Q.append(s)
                if len(subs)>maxsub: return None
    full=(1<<n)-1; V=[s for s in subs if s not in (1,full)]
    o={s:bin(s).count('1') for s in subs}
    V.sort(key=lambda s:-o[s]); mx=[]
    for s in V:
        if not any(s&~M==0 for M in mx): mx.append(s)
    def cj(m,g):
        r=0
        for i in elems(m): r|=1<<T[T[g][i]][inv[g]]
        return r
    conjs={M:{cj(M,g) for g in range(n)} for M in mx}
    NN=[M for M in mx if len(conjs[M])>1]
    core={}
    for M in NN:
        c=full
        for x in conjs[M]: c&=x
        core[M]=c
    fac=lambda H,K:o[H]*o[K]==n*o[H&K]
    mk={s:sum(1<<i for i,M in enumerate(mx) if s&~M==0) for s in V}
    edge=lambda H,K: mk[H]&mk[K]==0 and not fac(H,K)
    par={s:s for s in V}; deg=Counter()
    def f(x):
        while par[x]!=x: par[x]=par[par[x]]; x=par[x]
        return x
    E=[]
    for i,H in enumerate(V):
        for K in V[:i]:
            if edge(H,K): deg[H]+=1; deg[K]+=1; par[f(H)]=f(K); E.append((H,K))
    comps=len({f(s) for s in V if deg[s]})
    good={s:[M for M in NN if s&~core[M] and not fac(s,M)] for s in V}
    # step 1
    for s in V:
        for M in good[s]: assert any(edge(s,c) for c in conjs[M]),'step1'
    # step 2: T1T2=G => some L good for both
    for a in NN:
        for b in NN:
            if a!=b and fac(a,b): assert any(a in good[s] and b in good[s] for s in V),'step2'
    badE=sum(1 for H,K in E if not good[H] and not good[K])
    # every nilpotent group has all maximals normal; non-nilpotent has a non-normal one
    return dict(n=n,subs=len(subs),comps=comps,nn=len(NN),edges=len(E),bad_edges=badE,
                sig=(n,tuple(sorted(Counter(o.values()).items())),len(E),len(NN)))
if __name__=='__main__':
    t0=time.time(); random.seed(1); lim=float(sys.argv[1])
    # 2^{1+4}_+ = SmallGroup(32,49): D8 o D8 as signed 4x4 monomial matrices on 8 points
    import itertools
    def mat(M):  # signed perm matrix on +-e_i
        r=[]
        for s in (0,1):
            for i in range(4):
                j=[k for k in range(4) if M[i][k]][0]; r.append(j+4*(s^(M[i][j]<0)))
        return tuple(r)
    kr=lambda A,B:[[A[i//2][j//2]*B[i%2][j%2] for j in range(4)] for i in range(4)]
    I=[[1,0],[0,1]];X=[[0,1],[1,0]];Z=[[1,0],[0,-1]]
    r=analyse(gen([mat(kr(X,I)),mat(kr(Z,I)),mat(kr(I,X)),mat(kr(I,Z))],100),5000)
    print('2^{1+4}_+ (nilpotent):',{k:r[k] for k in r if k!='sig'},flush=True)
    seen={}; tried=0
    while time.time()-t0<lim:
        # random subgroups of S_a x S_b x S_c on <= 12 points
        parts=random.choice([(7,),(8,),(9,),(4,4),(3,4),(5,3),(4,3,3),(6,4),(5,5),(8,2),(3,3,3),(8,3),(4,4,2),(7,3)])
        def rp():
            out=[];k=0
            for p in parts:
                q=list(range(k,k+p)); random.shuffle(q); out+=q; k+=p
            g=tuple(out)
            for _ in range(random.choice([0,0,1,2])): g=mul(g,g)
            return g
        L=gen([rp() for _ in range(random.choice([2,2,3,4]))],360); tried+=1
        if not L or len(L)<6: continue
        key=(len(L),tuple(sorted(Counter(sum(1<<c for c in [cyc(x)]) for x in L).items()))) if 0 else None
        # cheap invariant: multiset of cycle types
        def ct(p):
            s=set();r=[]
            for i in range(len(p)):
                if i not in s:
                    c=0
                    while i not in s: s.add(i); i=p[i]; c+=1
                    r.append(c)
            return tuple(sorted(r))
        key=(parts,tuple(sorted(Counter(map(ct,L)).items())))
        if key in seen: continue
        seen[key]=None; r=analyse(L,900)
        if r is None: continue
        seen[key]=r
        if r['nn'] and r['comps']!=1: print('COUNTEREXAMPLE',r,parts,flush=True)
    R={r['sig']:r for r in seen.values() if r}
    N=[r for r in R.values() if r['nn']]
    print('non-nilpotent, distinct signatures:',len(N),'max order',max(r['n'] for r in N),
      'all connected:',all(r['comps']==1 for r in N),'with bad-bad edges:',sum(r['bad_edges']>0 for r in N))
    print('orders',sorted(Counter(r['n'] for r in N).items()))
