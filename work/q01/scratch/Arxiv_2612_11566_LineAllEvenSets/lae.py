# line-all-even / all-even SAT search on symmetric pools; arithmetic mod a big prime
import sys,itertools,time,random
from collections import defaultdict
import pycryptosat
from pysat.card import CardEnc
P=None
def setprime(m):
    global P
    from sympy import isprime
    k=(1<<50)//m
    while not isprime(k*m+1): k+=1
    P=k*m+1; return P
def root(m):
    from sympy import primefactors
    for g in range(2,200):
        z=pow(g,(P-1)//m,P)
        if all(pow(z,m//q,P)!=1 for q in primefactors(m)): return z
def norm(d):
    for c in d:
        if c%P:
            i=pow(c,-1,P); return tuple(x*i%P for x in d)
    return None
def cross(a,b): return ((a[1]*b[2]-a[2]*b[1])%P,(a[2]*b[0]-a[0]*b[2])%P,(a[0]*b[1]-a[1]*b[0])%P)
def sub(a,b): return tuple((x-y)%P for x,y in zip(a,b))
def dot(a,b): return sum(x*y for x,y in zip(a,b))%P
def orbits(pts,gens):
    idx={p:i for i,p in enumerate(pts)}; orb=[-1]*len(pts); reps=[]
    for i in range(len(pts)):
        if orb[i]<0:
            st=[i];orb[i]=len(reps)
            while st:
                j=st.pop()
                for g in gens:
                    q=idx[g(pts[j])]
                    if orb[q]<0: orb[q]=len(reps);st.append(q)
            reps.append(i)
    return orb,len(reps)
def linegroups(pts):
    G=defaultdict(lambda: defaultdict(set))
    for i in range(len(pts)):
        seen=defaultdict(list)
        for j in range(i+1,len(pts)):
            seen[norm(sub(pts[j],pts[i]))].append(j)
        for d,js in seen.items():
            k=cross(pts[i],d)
            G[d][k].update([i]+js)
    return G
def checkcounts(S):
    L=linegroups(S); n=len(S)
    bad=[d for d,g in L.items() if (n-sum(len(s)-1 for s in g.values()))%2]
    return (n%2==0 and not bad),L
def planes_bad(S,L,limit=1):
    ds=list(L); seen=set(); bad=[]
    for a,b in itertools.combinations(ds,2):
        u=norm(cross(a,b))
        if u in seen: continue
        seen.add(u)
        if len({dot(p,u) for p in S})%2:
            bad.append(u)
            if len(bad)>=limit: return bad
    return bad
def solve(pts,gens=(),maxn=None,allev=False,tl=300,planar=False,forbid=()):
    pts=list(dict.fromkeys(pts)); orb,no=orbits(pts,gens)
    size=[0]*no
    for o in orb: size[o]+=1
    s=pycryptosat.Solver(time_limit=tl) ; nv=[no]; cache={}
    def new(): nv[0]+=1; return nv[0]
    def occ(os):
        if len(os)==1: return next(iter(os))+1
        if os in cache: return cache[os]
        y=new(); cache[os]=y
        for o in os: s.add_clause([-(o+1),y])
        s.add_clause([-y]+[o+1 for o in os]); return y
    def xor0(par):
        v=[k for k,c in par.items() if c%2]
        if v: s.add_xor_clause(v,False)
    par=defaultdict(int)
    for o in range(no): par[o+1]+=size[o]
    xor0(par)
    G=linegroups(pts); done=set()
    for d,g in G.items():
        par=defaultdict(int)
        for k,line in g.items():
            par[occ(frozenset(orb[i] for i in line))]+=1
            for i in line: par[orb[i]+1]+=1
        key=frozenset(k for k,c in par.items() if c%2)
        if key in done: continue
        done.add(key); xor0(par)
    s.add_clause([o+1 for o in range(no)])
    ix={p:i for i,p in enumerate(pts)}
    for F in forbid: s.add_clause([-(orb[ix[p]]+1) for p in F])
    if maxn:
        lits=[orb[i]+1 for i in range(len(pts))]
        # copies for repeated literals
        c=[]
        for i,l in enumerate(lits):
            y=new(); s.add_clause([-l,y]); c.append(y)
        e=CardEnc.atmost(lits=c,bound=maxn,top_id=nv[0],encoding=6); nv[0]=max(nv[0],e.nv)
        for cl in e.clauses: s.add_clause(cl)
    t=time.time(); it=0
    while True:
        r,m=s.solve(); it+=1
        if r is None: return 'TIMEOUT',it
        if not r: return 'UNSAT',it
        S=[pts[i] for i in range(len(pts)) if m[orb[i]+1]]
        if planar:
            ok,L=checkcounts(S)
            if ok and len(L)>1: return 'FOUND',S
            s.add_clause([-(orb[i]+1) if m[orb[i]+1] else orb[i]+1 for i in range(len(pts))]); continue
        # spanning?
        n0=None
        if len(S)>=3:
            for a,b in itertools.combinations(S[1:],2):
                u=cross(sub(a,S[0]),sub(b,S[0]))
                if any(u): n0=norm(u);break
        if n0 is None or all(dot(p,n0)==dot(S[0],n0) for p in S):
            if n0 is None: n0=norm((random.randrange(P),random.randrange(P),random.randrange(P)))
            c0=dot(S[0],n0)
            s.add_clause(sorted({orb[i]+1 for i in range(len(pts)) if dot(pts[i],n0)!=c0})); 
        elif 0: pass
        else:
            ok,L=checkcounts(S); assert ok
            if not allev: return 'FOUND',S
            bad=planes_bad(S,L,20)
            if not bad: return 'ALLEVEN',S
            for u in bad:
                g=defaultdict(set)
                for i,p in enumerate(pts): g[dot(p,u)].add(orb[i])
                par=defaultdict(int)
                for os in g.values(): par[occ(frozenset(os))]+=1
                xor0(par)
        if time.time()-t>tl: return 'TIMEOUT',it
