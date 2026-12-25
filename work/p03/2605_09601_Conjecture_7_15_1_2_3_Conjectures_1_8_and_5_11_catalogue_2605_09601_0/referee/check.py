"""Referee's own check: Camb(c) from c-sorting words, float reflection representation, bitsets, flips at atoms.
Checks for every base point: lattice, (2,m) polygons up and down, AC-correspondences, and part (3) of Conj 7.15
with the arrow-count mutation of Definition 7.12 (both admissible weight choices)."""
import sys, itertools, math
from math import gcd
D={'A2':(2,{(0,1):3},[1,1]),'B2':(2,{(0,1):4},[1,2]),'G2':(2,{(0,1):6},[1,3]),
'A3':(3,{(0,1):3,(1,2):3},[1]*3),'B3':(3,{(0,1):4,(1,2):3},[1,2,2]),'A4':(4,{(0,1):3,(1,2):3,(2,3):3},[1]*4),
'B4':(4,{(0,1):4,(1,2):3,(2,3):3},[1,2,2,2]),'D4':(4,{(0,1):3,(1,2):3,(1,3):3},[1]*4),'F4':(4,{(0,1):3,(1,2):4,(2,3):3},[1,1,2,2]),
'D5':(5,{(0,1):3,(1,2):3,(2,3):3,(2,4):3},[1]*5),
'A1B2':(3,{(1,2):4},[1,1,2]),'H3':(3,{(0,1):5,(1,2):3},None),'H4':(4,{(0,1):5,(1,2):3,(2,3):3},None)}
def group(n,E):
    M=[[1.0 if i==j else -math.cos(math.pi/E.get((min(i,j),max(i,j)),2)) for j in range(n)] for i in range(n)]
    ref=lambda i,v:tuple(v[k]-(2*sum(M[i][j]*v[j] for j in range(n)) if k==i else 0) for k in range(n))
    key=lambda v:tuple(round(x*1e6)+0 for x in v)
    R=[tuple(float(i==j) for j in range(n)) for i in range(n)]; R+=[tuple(-x for x in v) for v in R]
    ix={key(v):k for k,v in enumerate(R)}; k=0
    while k<len(R):
        for i in range(n):
            w=ref(i,R[k])
            if key(w) not in ix: ix[key(w)]=len(R); R.append(w)
        k+=1
    act=[[ix[key(ref(i,v))] for v in R] for i in range(n)]; pos=[min(v)>-1e-9 for v in R]
    return R,act,pos
def camb(n,E,c):
    R,act,pos=group(n,E); m=len(R); e=tuple(range(m))
    # element w stored as w^{-1} on roots; left descent s iff w^{-1}(alpha_s)<0
    W={e:0}; q=[e]   # all of W : w -> w s : (ws)^{-1}=s w^{-1}
    for w in q:
        for s in range(n):
            x=tuple(act[s][a] for a in w)
            if x not in W: W[x]=0; q.append(x)
    out=[]
    for w in q:
        cur=w; prev=set(range(n)); ok=True
        while cur!=e and ok:
            blk=set()
            for s in c:
                if not pos[cur[s]]:       # peel s from the left: (s w)^{-1}=w^{-1}s
                    blk.add(s); cur=tuple(cur[act[s][a]] for a in range(m))
            ok=blk<=prev; prev=blk
        if ok: out.append(sum(1<<a for a in range(m) if pos[a] and not pos[w[a]]))
    out.sort(key=lambda v:(bin(v).count('1'),v)); N=len(out)
    up=[[j for j in range(N) if j!=i and out[i]&~out[j]==0] for i in range(N)]
    cov=set()
    for i in range(N):
        S=set(up[i]); nn=set()
        for j in up[i]: nn|=set(up[j])
        cov|={(i,j) for j in S-nn}
    return len(q),N,frozenset(cov)
def nbr(N,cov):
    u=[[] for _ in range(N)]; d=[[] for _ in range(N)]
    for a,b in cov: u[a].append(b); d[b].append(a)
    return u,d
def filt(N,u):
    F=[0]*N
    def f(a):
        if not F[a]:
            F[a]=1<<a
            for b in u[a]: F[a]|=f(b)
        return F[a]
    for a in range(N): f(a)
    return F
def chains(x,y,u,I):
    r=[]
    for s in u[x]:
        if I>>s&1:
            p=[s]
            while p[-1]!=y:
                t=[z for z in u[p[-1]] if I>>z&1]; assert len(t)==1; p+=t
            r.append(p)
    assert len(r)==2 and not set(r[0][:-1])&set(r[1][:-1]) and len(r[0])+len(r[1])==bin(I).count('1')
    return r
def examine(N,cov,n):
    u,d=nbr(N,cov); U=filt(N,u); L=filt(N,d); full=(1<<N)-1
    iu={v:i for i,v in enumerate(U)}; il={v:i for i,v in enumerate(L)}
    assert full in iu and full in il
    for a in range(N):
        for b in range(a): assert U[a]&U[b] in iu and L[a]&L[b] in il,'not lattice'
    z=iu[full]; t=il[full]; quiver={}
    for x in range(N):
        for a,b in itertools.combinations(u[x],2):
            y=iu[U[a]&U[b]]; r=chains(x,y,u,U[x]&L[y]); l=sorted(map(len,r)); assert l[0]==2
            if x==z and l[1]>2:
                lo=max(r,key=len)[0]; quiver[lo,a+b-lo]=l[1]
        for a,b in itertools.combinations(d[x],2):
            y=il[L[a]&L[b]]; r=chains(x,y,d,L[x]&U[y]); assert min(map(len,r))==2
    ac=[(a,b) for a in u[z] for b in d[t] if U[a]|L[b]==full and not U[a]&L[b]]
    assert len(ac)==n==len(u[z])==len(d[t])==len({b for a,b in ac})==len({a for a,b in ac})
    return u,U,quiver
def mut(q,d,i):   # q:{(x,y):number of arrows}
    r=dict(q)
    for (j,a),p in q.items():
        for (b,k),s in q.items():
            if a==i==b:
                num=p*s*gcd(d[j],d[k])*d[i]; den=gcd(d[j],d[i])*gcd(d[i],d[k]); assert num%den==0
                r[j,k]=r.get((j,k),0)+num//den
    r={((y,x) if i in(x,y) else (x,y)):v for (x,y),v in r.items()}
    return {(x,y):v-r.get((y,x),0) for (x,y),v in r.items() if v>r.get((y,x),0)}
def lab(q,d):
    o={}
    for (x,y),v in q.items():
        assert v==1; a,b=sorted((d[x],d[y])); o[x,y]={1:3,2:4,3:6}[b//a]; assert b%a==0
    return o
def weights(q,at):   # all admissible weights up to scaling (per component): solve from labels, all choices
    res=[]
    r=max([{3:1,4:2,6:3}[v] for v in q.values()],default=1)
    for w in itertools.product((1,r) if r>1 else (1,),repeat=len(at)):
        d=dict(zip(at,w))
        if all((d[x]==d[y])==(v==3) for (x,y),v in q.items()): res.append(d)
    assert res; return res
for t in sys.argv[1:]:
    n,E,dw=D[t]; seen=set(); flips=0
    for c in itertools.permutations(range(n)):
        k=tuple(c.index(a)<c.index(b) for a,b in E)
        if k in seen: continue
        seen.add(k); o,N,cov=camb(n,E,c)
        Q={0:cov}; todo=[0]; info={}
        for x in todo:
            u,U,q=examine(N,Q[x],n); info[x]=(u[x],q); assert U[x]==(1<<N)-1
            for a in u[x]:
                B=U[a]; new=frozenset((j,i) if (B>>j&1) and not B>>i&1 else (i,j) for i,j in Q[x])
                if a in Q: assert Q[a]==new
                else: Q[a]=new; todo.append(a)
        assert len(Q)==N
        if dw:   # part (3): correspondence of atoms: quiver iso (any bijection fixing x<->a)
            for x in range(N):
                at,q=info[x]
                for a in at:
                    at2,q2=info[a]
                    for d in weights(q,at):
                        m=lab(mut({e:1 for e in q},d,a),d); rest=[b for b in at if b!=a]; r2=[b for b in at2 if b!=x]
                        good=any(all(True for _ in [0]) and {(f[p],f[s]):v for (p,s),v in m.items()}==q2
                          for pm in itertools.permutations(r2) for f in [dict(zip(rest+[a],pm+(x,)))])
                        assert good; flips+=1
    print(t,'|W|',o,'elements',N,'orientations',len(seen),'(3)-checks',flips,'OK',flush=True)
