"""CEGAR: is there an acyclic arena on vertices 0..N-1 (edges u<w, 0 initial, no successor = sink), k target sets of
size <=2 (at most one colour per vertex), in which Adam wins but not with M=2 memory states?  UNSAT = none with N vertices."""
import sys, itertools, random, time
from functools import lru_cache
from pysat.solvers import Cadical153
k,N,TL=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]); seed=int(sys.argv[4]) if len(sys.argv)>4 else 0
random.seed(seed); M=2; full=(1<<k)-1; P=range(full+1)
cnt=0
def nv():
    global cnt; cnt+=1; return cnt
e={(u,w):nv() for u in range(N) for w in range(u+1,N)}
eve=[nv() for _ in range(N)]; col=[[nv() for c in range(k+1)] for _ in range(N)]
S=Cadical153()
add=S.add_clause
for u in range(N):
    add(col[u][:]); 
    for a,b in itertools.combinations(col[u],2): add([-a,-b])
add([col[0][0]])
for c in range(1,k+1):
    for t in itertools.combinations(range(N),3): add([-col[u][c] for u in t])
    # exactly two vertices of each colour is no restriction up to padding (isolated vertices); births ordered
born=[[nv() for c in range(k+1)] for _ in range(N)]
for u in range(N):
    for c in range(1,k+1):
        add([-born[u][c],col[u][c]]+([born[u-1][c]] if u else []))
        add([-col[u][c],born[u][c]])
        if u: add([-born[u-1][c],born[u][c]])
        if c>1: add([-born[u][c],born[u][c-1]])
A=[[nv() for p in P] for u in range(N)]; B=[[nv() for p in P] for u in range(N)]
for u in range(N):
    for p in P:
        for c in range(k+1): add([-B[u][p],-col[u][c],A[u][p|(1<<(c-1)) if c else p]])
        if p==full: add([-A[u][p]]); continue
        for w in range(u+1,N): add([-A[u][p],-eve[u],-e[u,w],B[w][p]])
        ch=[]
        for w in range(u+1,N):
            x=nv(); add([-x,e[u,w]]); add([-x,B[w][p]]); ch.append(x)
        z=nv()
        for w in range(u+1,N): add([-z,-e[u,w]])
        add([-A[u][p],eve[u],z]+ch)
add([B[0][0]])
# normal form: uncoloured vertices with at most one successor are useless except sinks; uncoloured Adam/Eve have >=2 or 0
downs=[sum(1<<t for t in P if t&s==t) for s in P]
def plus(F,c):
    if not c: return F
    r=0
    for s in P:
        if F>>s&1: r|=downs[s|1<<(c-1)]
    return r
def strategy(own,cl,suc):
    memo={}
    def J(u,F):
        q=memo.get((u,F))
        if q is not None: return q
        H=plus(F,cl[u])
        if H>>full&1: r=False
        elif not suc[u]: r=True
        elif own[u]: r=all(J(w,H) for w in suc[u])
        else: r=any(J(w,H) for w in suc[u])
        memo[u,F]=r; return r
    inc=[[] for _ in range(N)]; inc[0].append(1); groups=[None]*N; move={}
    def red(v):
        v=list(set(v)); return [a for a in v if not any(a!=b and a&b==a for b in v)]
    def ex(u):
        if u==N: return True
        v=red(inc[u]); random.shuffle(v)
        if len(v)<=M: return mv(u,v,0)
        return part(u,v,0,[])
    def part(u,v,i,g):
        if i==len(v): return mv(u,g[:],0)
        for q in range(len(g)):
            o=g[q]
            if J(u,o|v[i]):
                g[q]=o|v[i]
                if part(u,v,i+1,g): return True
                g[q]=o
        if len(g)<M:
            g.append(v[i])
            if part(u,v,i+1,g): return True
            g.pop()
        return False
    def mv(u,g,i):
        if i==len(g): 
            groups[u]=g[:]
            return ex(u+1)
        H=plus(g[i],cl[u])
        if not suc[u]: return mv(u,g,i+1)
        if own[u]:
            for w in suc[u]: inc[w].append(H)
            r=mv(u,g,i+1)
            for w in suc[u]: inc[w].pop()
            return r
        ss=[w for w in suc[u] if J(w,H)]; random.shuffle(ss)
        for w in ss:
            inc[w].append(H); move[u,i]=w
            r=mv(u,g,i+1)
            inc[w].pop()
            if r: return True
        return False
    if not ex(0): return None
    def cover(w,H):
        for q,G in enumerate(groups[w]):
            if H&G==H: return q
        best=0;bs=-1
        for q,G in enumerate(groups[w]):
            sc=(J(w,H|G),bin(H&G).count('1'))
            if bs==-1 or sc>bs: bs=sc;best=q
        return best
    mu={};pri={}
    for u in range(N):
        for q in range(M):
            G=groups[u][q] if q<len(groups[u]) else (groups[u][0] if groups[u] else 1)
            H=plus(G,cl[u])
            for w in range(u+1,N): mu[q,u,w]=cover(w,H)
            f=move.get((u,q)) if not own[u] and q<len(groups[u]) else None
            rest=[w for w in range(u+1,N) if w!=f]; random.shuffle(rest)
            rest.sort(key=lambda w:-(2*J(w,H)+any(H&X==H for X in groups[w])))
            pri[u,q]=([f] if f is not None else [])+rest
    return mu,pri
def refine(mu,pri):
    on=[[nv() for q in range(M)] for u in range(N)]; pe={}
    add([on[0][0]]); add([-on[0][1]])
    for u in range(N):
        for q in range(M):
            for w in range(u+1,N):
                x=pe[u,w,q]=nv(); add([-x,e[u,w]]); add([-x,on[u][q]])
                for w2 in pri[u,q]:
                    if w2==w: break
                    add([-x,eve[u],-e[u,w2]])
        out=[pe[u,w,q] for w in range(u+1,N) for q in range(M)]
        for a,b in itertools.combinations(out,2): add([-a,-b])
        if u:
            for q in range(M): add([-on[u][q]]+[pe[v,u,p] for v in range(u) for p in range(M) if mu[p,v,u]==q])
            add([-on[u][0],-on[u][1]])
    for c in range(1,k+1):
        ch=[]
        for u in range(N):
            y=nv(); add([-y,col[u][c]]); add([-y,on[u][0],on[u][1]]); ch.append(y)
        add(ch)
t0=time.time(); it=0
while True:
    if time.time()-t0>TL: print("k",k,"N",N,"TIMEOUT its",it); break
    if not S.solve(): print("k",k,"N",N,"UNSAT its",it,"t %.0f"%(time.time()-t0)); break
    m=S.get_model(); val=lambda x:m[x-1]>0
    own=[val(eve[u]) for u in range(N)]; cl=[[c for c in range(k+1) if val(col[u][c])][0] for u in range(N)]
    suc=[[w for w in range(u+1,N) if val(e[u,w])] for u in range(N)]
    st=strategy(own,cl,suc); it+=1
    if st is None:
        print("k",k,"N",N,"FOUND its",it,"t %.0f"%(time.time()-t0)); print([("AE"[own[u]],cl[u],suc[u]) for u in range(N)]); break
    refine(*st)
    if it%200==0: print("..",it,"%.0f"%(time.time()-t0),flush=True)
