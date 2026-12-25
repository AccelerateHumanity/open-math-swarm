# cross Tamari lattices of moon polyominoes: test Conj 6.1 (rowmotion) and 6.8 (PL rowmotion, m=2,3) on all moon polyominoes, grouped by Young shape
import sys,time
from itertools import product,combinations,permutations
from collections import Counter,defaultdict
def parts(n,mx=None):
    if n==0: yield (); return
    for x in range(min(n,mx or n),0,-1):
        for p in parts(n-x,x): yield (x,)+p
def moons(lam):
    # rows lengths permuted unimodally & nested column intervals: build all placements from longest row inward-nesting
    out=set();k=len(lam)
    # insert rows from longest to shortest: each next goes on top or bottom; col interval must be contained; columns then contiguous
    def rec(i,rows):
        if i==k: 
            out.add(tuple(rows));return
        for s in (0,1):
            nb=rows[-1] if s else rows[0]
            cont=rows  # intersection-free: all rows nested as sets: contained in shortest so far
            lo=max(r[0] for r in rows);hi=min(r[1] for r in rows)
            for a in range(lo,hi-lam[i]+1):
                r=(a,a+lam[i]); rec(i+1,(rows+[r]) if s else ([r]+rows))
    rec(1,[(0,lam[0])]);return out
def lattice(M):
    cells=[(i,j) for i,(a,b) in enumerate(M) for j in range(a,b)];C=set(cells);idx={c:t for t,c in enumerate(cells)};n=len(cells)
    inc=[0]*n; full=(1<<n)-1
    for p,q in combinations(cells,2):
        if p[0]<q[0] and p[1]>q[1] and (p[0],q[1]) in C and (q[0],p[1]) in C: inc[idx[p]]|=1<<idx[q];inc[idx[q]]|=1<<idx[p]
    # facets = max independent sets of inc
    F=[]
    def bk(R,P,X):
        if not P:
            if not X:F.append(R)
            return
        u=max((v for v in range(n) if (P|X)>>v&1),key=lambda v:bin(P&~inc[v]&~(1<<v)).count('1'))
        c=P&(inc[u]|1<<u)
        while c:
            b=c&-c;c^=b;v=b.bit_length()-1;nb=full&~inc[v]&~b
            bk(R|b,P&nb,X&nb);P^=b;X|=b
    bk(0,full,0)
    ix={f:i for i,f in enumerate(F)};N=len(F);up=[[] for _ in F]
    by=defaultdict(list)
    for f in F:
        t=f
        while t: b=t&-t;t^=b;by[f^b].append((b,ix[f]))
    for v in by.values():
        assert len(v)<=2
        if len(v)==2:
            (b,i),(c,j)=v;p,q=cells[b.bit_length()-1],cells[c.bit_length()-1]
            if p[0]>q[0]: up[i].append(j)   # move north-east = up
            else: up[j].append(i)
    return N,up
def analyse(M,ms):
    N,up=lattice(M);down=[[] for _ in range(N)];deg=[0]*N
    for i in range(N):
        for j in up[i]:down[j].append(i)
    deg=[len(d) for d in down];o=[i for i in range(N) if not deg[i]];assert len(o)==1
    for i in o:
        for j in up[i]:
            deg[j]-=1
            if not deg[j]:o.append(j)
    assert len(o)==N
    le=[0]*N;ln=[0]*N;pr=[-1]*N
    for i in o:
        le[i]|=1<<i
        for j in up[i]:
            le[j]|=le[i]
            if ln[i]+1>ln[j]:ln[j]=ln[i]+1;pr[j]=i
    # label: minimal j with j<=x, not <=y : JI
    ji=[i for i in range(N) if len(down[i])==1];J=0
    for j in ji:J|=1<<j
    def lab(y,x):
        s=le[x]&~le[y]&J
        for j in ji:
            if s>>j&1 and s & le[j]==1<<j and all(le[k]>>j&1 for k in ji if s>>k&1): return j
        raise Exception("not SD")
    D=[frozenset(lab(y,x) for y in down[x]) for x in range(N)];U=[frozenset(lab(x,y) for y in up[x]) for x in range(N)]
    inv={u:i for i,u in enumerate(U)};assert len(inv)==N
    seen=set();res=Counter()
    for x in range(N):
        if x in seen:continue
        c=s=0
        while x not in seen:seen.add(x);c+=1;s+=len(D[x]);x=inv[D[x]]
        res[c,s]+=1
    out=[res]
    if ms:
        x=o[-1];seq=[]
        while pr[x]>=0:seq.append(lab(pr[x],x));x=pr[x]
        assert len(seq)==len(ji)==len(set(seq)),"extremal"
        pos={j:t for t,j in enumerate(seq)};k=len(seq);co=set()
        for d in D:
            for a,b in combinations(d,2):co.add((pos[a],pos[b]));co.add((pos[b],pos[a]))
        import networkx as nx
        G=nx.Graph();G.add_nodes_from(range(k));G.add_edges_from((a,b) for a in range(k) for b in range(a) if (a,b) not in co)
        Q=[tuple(q) for q in nx.find_cliques(G)];th=[[q for q in Q if v in q] for v in range(k)]
        for m in ms:
            pts=[()]
            for v in range(k):
                cs=[[u for u in q if u<v] for q in th[v]];pts=[p+(t,) for p in pts for t in range(m-max(sum(p[u] for u in q) for q in cs)+1)]
                if len(pts)>40000:break
            if len(pts)>40000:out.append(None);continue
            seen=set();res=Counter()
            for p in pts:
                if p in seen:continue
                c=s=0
                while p not in seen:
                    seen.add(p);c+=1;s+=sum(p);y=list(p)
                    for v in range(k):y[v]=m-max(sum(y[u] for u in q) for q in th[v])
                    p=tuple(y)
                res[c,s]+=1
            if m==1:assert res==out[0],"m=1"
            out.append(res)
    return N,out
if __name__=="__main__":
    n0,n1,ms=int(sys.argv[1]),int(sys.argv[2]),eval(sys.argv[3])
    for n in range(n0,n1+1):
        t=time.time();cnt=sh=0
        for lam in parts(n):
            if len(lam)<2 or lam[0]<2:continue
            if len(lam)>lam[0]: continue
            ref=None;sh+=1
            for M in moons(lam):
                N,r=analyse(M,ms);cnt+=1
                if ref is None:ref=(M,N,r)
                elif N!=ref[1]:print("SIZE",M,ref[0])
                else:
                    for a,b,m in zip(r,ref[2],[0]+ms):
                        if a!=b:print("DIFF m",m,lam,M,ref[0],sorted((a-b).items())[:5] if a and b else "cap",sorted((b-a).items())[:5] if a and b else "");sys.stdout.flush()
        print("n",n,"shapes",sh,"moons",cnt,"t %.1f"%(time.time()-t),flush=True)
