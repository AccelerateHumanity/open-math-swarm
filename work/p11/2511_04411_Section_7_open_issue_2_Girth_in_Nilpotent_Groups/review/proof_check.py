# Independent check on groups of order p^3, p^4 (p=3,5) and 3^5, built by iterated central extensions
# of power-commutator presentations.  Tested: D(G) has an edge <=> G' not in <p-th powers> <=> triangle.
import itertools, random, sys, time
from collections import Counter
random.seed(1)
def collect(word,n,p,P,C):
    """word: list of generator indices; g_i^p=P[i], g_j g_i = g_i g_j C[j,i] (j>i), central series pres."""
    e=[0]*n; st=list(reversed(word))
    while st:
        g=st.pop()
        # e * g : move g left past the letters with index > g
        tail=[]
        for j in range(g+1,n):
            for _ in range(e[j]): tail+= [j]+list(C[j,g])
            e[j]=0
        e[g]+=1
        st.extend(reversed(tail))
        if e[g]==p:
            e[g]=0; st.extend(reversed(P[g])) if not tail else st.extend(reversed(P[g]))
    return tuple(e)
def w(e): return [i for i,k in enumerate(e) for _ in range(k)]
def table(n,p,P,C):
    E=list(itertools.product(range(p),repeat=n)); ix={e:i for i,e in enumerate(E)}
    R=[[ix[collect(w(e)+[g],n,p,P,C)] for e in E] for g in range(n)]
    N=len(E); I=list(range(N))
    def act(word):
        v=I
        for g in word: v=[R[g][x] for x in v]
        return v
    if any(len(set(r))!=N for r in R): return None
    for i in range(n):
        if act([i]*p)!=act(P[i]): return None
        for j in range(i+1,n):
            if act([j,i])!=act([i,j]+list(C[j,i])): return None
    # relations hold on a transitive action on p^n points => presentation has order exactly p^n
    cols=[act(w(e)) for e in E]
    return [[cols[b][a] for b in range(N)] for a in range(N)]
def nullspace(rows,m,p):
    rows=[r[:] for r in rows]; piv=[]; r=0
    for c in range(m):
        k=next((i for i in range(r,len(rows)) if rows[i][c]%p),None)
        if k is None: continue
        rows[r],rows[k]=rows[k],rows[r]; inv=pow(rows[r][c],-1,p); rows[r]=[x*inv%p for x in rows[r]]
        for i in range(len(rows)):
            if i!=r and rows[i][c]: f=rows[i][c]; rows[i]=[(a-f*b)%p for a,b in zip(rows[i],rows[r])]
        piv.append(c); r+=1
    B=[]
    for f in range(m):
        if f in piv: continue
        v=[0]*m; v[f]=1
        for i,c in enumerate(piv): v[c]=-rows[i][f]%p
        B.append(v)
    return B
def tests(n,p,P,C):
    def d(a,b):
        x=collect(a,n+1,p,P,C); y=collect(b,n+1,p,P,C); assert x[:n]==y[:n]; return (x[n]-y[n])%p
    out=[]; W=lambda x: w(collect(x,n+1,p,P,C))
    for i in range(n):
        out.append(d(P[i]+[i],[i]+P[i]))
        for j in range(i+1,n):
            out.append(d(P[j]+[i],[j]*(p-1)+W([j,i]))); out.append(d([j]+P[i],W([j,i])+[i]*(p-1)))
            for k in range(j+1,n): out.append(d(W([k,j])+[i],[k]+W([j,i])))
    return out
def extend(n,p,P,C,cap):
    keys=[('P',i) for i in range(n)]+[('C',j,i) for i in range(n) for j in range(i+1,n)]
    def mk(t):
        P2=[P[i]+[n]*t[i] for i in range(n)]+[[]]; C2={(n,i):[] for i in range(n)}
        for q,k in zip(t[n:],keys[n:]): C2[k[1],k[2]]=C[k[1],k[2]]+[n]*q
        return P2,C2
    m=len(keys); assert not any(tests(n,p,*mk([0]*m))) or True
    base=tests(n,p,*mk([0]*m)); assert not any(base)
    cols=[tests(n,p,*mk([int(a==b) for b in range(m)])) for a in range(m)]
    B=nullspace([list(r) for r in zip(*cols)],m,p)
    it=itertools.product(range(p),repeat=len(B)) if p**len(B)<=cap else ([random.randrange(p) for _ in B] for _ in range(cap))
    for co in it: yield mk([sum(c*b[i] for c,b in zip(co,B))%p for i in range(m)])
class Gp:
    def __init__(s,T,p):
        s.T=T; s.N=N=len(T); s.p=p; s.e=0
        s.inv=[r.index(0) for r in T]
        def pw(x):
            y=0
            for _ in range(p): y=T[y][x]
            return y
        s.pw=[pw(x) for x in range(N)]
        s.cl=[sum(T[a][b]==T[b][a] for b in range(N)) for a in range(N)]
    def invariant(s):
        T=s.T;N=s.N
        o=[0 if x==0 else 1 if s.pw[x]==0 else 2 if s.pw[s.pw[x]]==0 else 3 for x in range(N)]
        r=Counter(s.pw)
        a=[(o[x],s.cl[x],r[x],s.cl[s.pw[x]]) for x in range(N)]
        cm=Counter(T[T[x][y]][s.inv[T[y][x]]] for x in range(N) for y in range(N))
        cent=[tuple(sorted(Counter(a[y] for y in range(N) if T[x][y]==T[y][x]).items())) for x in range(N)]
        return hash(tuple(sorted(Counter((a[x],cm[x],cent[x]) for x in range(N)).items())))
    def gen(s,gs):
        S={0};fr=[0]
        while fr:
            nx=[]
            for x in fr:
                for g in gs:
                    y=s.T[x][g]
                    if y not in S:S.add(y);nx.append(y)
            fr=nx
        return S
    def powerful(s):
        A=s.gen(set(s.pw)); T=s.T
        return all(T[T[x][y]][s.inv[T[y][x]]] in A for x in range(s.N) for y in range(x))
    def subgroups(s):
        T=s.T; layer={1:((0,),())}; allS={1:1}
        size=1
        while size<s.N:
            nx={}
            for m,(els,gs) in layer.items():
                done=m
                for g in range(s.N):
                    if done>>g&1: continue
                    if m>>s.pw[g]&1 and all(m>>T[T[g][h]][s.inv[g]]&1 for h in gs):
                        new=list(els);x=g
                        for _ in range(s.p-1): new+=[T[h][x] for h in els]; x=T[x][g]
                        k=0
                        for h in new:k|=1<<h
                        done|=k; nx.setdefault(k,(tuple(new),gs+(g,)))
            size*=s.p; layer=nx
            for k in nx: allS[k]=size
        return allS
def edges_triangle(G):
    S=G.subgroups();N=G.N;p=G.p
    mx=[k for k,z in S.items() if z==N//p]
    V=[k for k,z in S.items() if 1<z<N]
    mm=[sum(1<<i for i,M in enumerate(mx) if k&~M==0) for k in V]
    adj=[0]*len(V);m=0
    for i,H in enumerate(V):
        for j in range(i):
            if mm[i]&mm[j]==0 and S[H]*S[V[j]]//(H&V[j]).bit_count()<N: adj[i]|=1<<j;adj[j]|=1<<i;m+=1
    tri=any(adj[i]&adj[j] for i in range(len(V)) for j in range(i) if adj[i]>>j&1)
    return len(V),m,tri
def run(p,top,cap):
    level=[([[]],{})]
    for n in range(1,top):
        seen={}
        for P,C in level:
            for P2,C2 in extend(n,p,P,C,cap):
                T=table(n+1,p,P2,C2); assert T is not None
                G=Gp(T,p);v=G.invariant()
                if v not in seen: seen[v]=((P2,C2),G)
        level=[x[0] for x in seen.values()]
        np=0;bad=0
        for _,G in seen.values():
            V,m,tri=edges_triangle(G);pf=G.powerful();np+=not pf
            if not((m>0)==(not pf)==tri): bad+=1;print("MISMATCH",V,m,tri,pf)
        print(f"order {p}^{n+1}: {len(seen)} groups distinguished, {np} non-powerful, mismatches {bad}",flush=True)
run(3,4,2000); run(5,4,120); run(3,5,int(sys.argv[1]) if len(sys.argv)>1 else 250)
