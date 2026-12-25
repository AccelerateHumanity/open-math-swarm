"""Independent recheck (own code, not derived from the Lean tables) of the finite facts and of the
omega^2 construction (on a truncation: rows 1..N, where each sweep over c>n is finite)."""
import itertools, random
from collections import deque
random.seed(1)
# ---------- cube geometry: coordinates are ints, INF = infinity, right-hand rule
INF=99
def rot(i,v):
    x,y,z=v
    return [(x,-z,y),(z,y,-x),(-y,x,z)][i]
def cells(rows):
    M=[0]+[s*r for r in rows for s in(1,-1)]
    return [tuple(v) for j in range(3) for e in(INF,-INF) for p in itertools.product(M,M)
            for v in [list(p[:j])+[e]+list(p[j:])]]
def twist(C,idx,i,a,k):            # permutation as list: T[c] = image index
    out=[]
    for n,v in enumerate(C):
        if v[i]==a:
            for _ in range(k): v=rot(i,v)
            out.append(idx[v])
        else: out.append(n)
    return out
A_,C_=1,2
allc=cells([A_,C_]); Q=[v for v in allc if sorted(map(abs,v))==[A_,C_,INF]]; ix={v:n for n,v in enumerate(Q)}
assert len(Q)==48
val={'a':A_,'c':C_,'f':INF}
T={(k,i,s,p):twist(Q,ix,i,s*val[k],p) for k in 'acf' for i in range(3) for s in(1,-1) for p in(1,2,3)}
R2=T['f',0,1,2]
# clusters = orbits
def orbits(gens):
    seen=[-1]*48;n=0
    for q in range(48):
        if seen[q]<0:
            st=[q];seen[q]=n
            while st:
                x=st.pop()
                for g in gens:
                    if seen[g[x]]<0: seen[g[x]]=n;st.append(g[x])
            n+=1
    return seen,n
cl,n=orbits(T.values()); assert n==2 and cl.count(0)==24
print('48 cells, two orbits of 24: ok')
cax=[next(j for j in range(3) if abs(v[j])==C_) for v in Q]
phi=[ix[tuple(-t if abs(t)==INF else t for t in v)] for v in Q]
assert all(cl[phi[q]]!=cl[q] for q in range(48))
solved=[(next(j for j in range(3) if abs(v[j])==INF),max(v)==INF) for v in Q]
mirror=[(a,not b) for a,b in solved]
COL=sorted(set(solved))
def balanced(s): return all(sum(cl[q]==o and s[q]==g for q in range(48))==4 for o in(0,1) for g in COL)
def good(s): return balanced(s) and all(s[R2[q]]==s[q] for q in range(48))
assert good(solved) and good(mirror)
# ---------- facts used in Lemma B, for both clusters
AX=range(3);SG=(1,-1)
for o in (0,1):
    CL=[q for q in range(48) if cl[q]==o]; Xw=[[q for q in CL if cax[q]==w] for w in AX]
    assert all(len(X)==8 for X in Xw)
    mv=[q for q in CL if R2[q]!=q]; assert len(mv)==4
    layer=lambda k,x,s:[q for q in CL if Q[q][x]==s*val[k]]
    for x in AX:
      for s in SG:
        ra,rc,fx=layer('a',x,s),layer('c',x,s),layer('f',x,s)
        # each ring/face has 4 cells of the cluster, a single 4-cycle of the quarter-turn
        for k,L in (('a',ra),('c',rc),('f',fx)):
            g=T[k,x,s,1]; q=L[0]; assert len(L)==4 and {q,g[q],g[g[q]],g[g[g[q]]]}==set(L)
        assert set(rc)<=set(Xw[x]) and not set(fx)&set(Xw[x])
        h=T['c',x,s,2]; assert all(h[q]!=q for q in rc)     # w = x : two disjoint pairs in X_x
        for y in AX:
          if y==x: continue
          for t in SG:
            assert len(set(ra)&set(layer('c',y,t)))==1      # (i) O
            ha=T['a',x,s,2]; F=layer('f',y,t)
            assert any(q in ra and ha[q] not in F for q in F) # (i) G
            hf=T['f',y,t,2]; hc=T['c',x,s,2]
            assert any(len({u,hc[u],hf[u]})==3 and hc[u] in Xw[x] and hf[u] in Xw[x] for u in Xw[x]) # (ii) F
        for w in AX:
          if w==x: continue
          ha=T['a',x,s,2]; pa=[q for q in Xw[w] if ha[q]!=q]
          assert len(pa)==2 and ha[pa[0]]==pa[1] and set(pa)<=set(Xw[w])
          assert all(ha[phi[q]]==phi[ha[q]] and phi[q]!=q for q in pa)
          for t in SG:
            hf=T['f',x,t,2]; pf=[q for q in Xw[w] if hf[q]!=q]
            assert len(pf)==2 and hf[pf[0]]==pf[1] and not set(pa)&set(pf)   # (iii) w!=x, F
for (k,i,s,p),g in T.items():
    if k=='c' or p==2: assert all(cax[g[q]]==cax[q] for q in range(48))
    assert all((cax[g[q]]==i)==(cax[q]==i) for q in range(48))
    if k!='f': assert all(g[phi[q]]==phi[g[q]] for q in range(48))
print('geometric facts of Lemma B: ok')
# ---------- the two colourings of Lemma B for random cluster preserving pi
def pairs(o):
    m=[q for q in range(48) if cl[q]==o and R2[q]!=q]; p=m[0]; r=next(q for q in m if q not in(p,R2[p])); return p,r
def fill(cells_,pre,cnt):
    """colour cells_ with counts cnt extending pre"""
    c={q:pre[q] for q in cells_ if q in pre}; left=dict(cnt)
    for g in c.values(): left[g]-=1
    assert min(left.values())>=0
    pool=[g for g in COL for _ in range(left[g])]; random.shuffle(pool)
    rest=[q for q in cells_ if q not in c]; assert len(rest)==len(pool)
    c.update(zip(rest,pool)); return c
def col1(o,X):
    p,r=pairs(o); g0,g1,*_=COL; pre={p:g0,R2[p]:g0,r:g1,R2[r]:g1}
    out=[q for q in range(48) if cl[q]==o and q not in X]
    return {**fill(X,pre,{g:2 if g in(g0,g1) else 1 for g in COL}),**fill(out,pre,{g:2 if g in(g0,g1) else 3 for g in COL})}
def rand_pi():
    pi=[0]*48
    for o in(0,1):
        L=[q for q in range(48) if cl[q]==o];M=L[:];random.shuffle(M)
        for a,b in zip(L,M): pi[a]=b
    return pi
from collections import Counter
for _ in range(3000):
    pi=rand_pi(); inv=[0]*48
    for q in range(48): inv[pi[q]]=q
    x=random.randrange(3); X=[pi[q] for q in range(48) if cl[q]==0 and cax[q]==x]
    s=col1(0,X); s.update(col1(1,[q for q in range(48) if cl[q]==1][:8])); assert good(s)
    assert set(Counter(s[q] for q in X).values())<={1,2} and len({s[q] for q in X})==6
    # second colouring
    p,r=pairs(0); w=next(w for w in AX if w not in(cax[inv[p]],cax[inv[r]]))
    Xc=[q for q in range(48) if cl[q]==0 and cax[q]==w]
    d=col1(1,[pi[phi[q]] for q in Xc])
    B=[q for q in Xc if pi[q] not in(R2[p],R2[r])]; V=[]
    for q in B:
        if len(V)<3 and all(d[pi[phi[q]]]!=d[pi[phi[u]]] for u in V): V.append(q)
    assert len(V)==3
    pre={pi[q]:COL[3] for q in V}; pre.update({p:COL[0],R2[p]:COL[0],r:COL[1],R2[r]:COL[1]})
    X=[pi[q] for q in Xc]; out=[q for q in range(48) if cl[q]==0 and q not in X]
    s=fill(X,pre,{g:3 if g==COL[3] else 1 for g in COL}); s.update(fill(out,pre,{g:1 if g==COL[3] else 3 for g in COL})); s.update(d)
    assert good(s)
    assert all({a,b}<=set(V) for a,b in itertools.combinations(Xc,2) if s[pi[a]]==s[pi[b]])
print('both colourings exist for 3000 random pi: ok')
# ---------- 3-cycles and words. Word = list of letters performed in time order.
# letters ('n',i,s,p) row n, ('c',i,s,p) row c, 'r' = R^2
LET=[('n',i,s,p) for i in AX for s in SG for p in(1,2,3)]+[('c',i,s,p) for i in AX for s in SG for p in(1,2,3)]+['r']
def loc(l): return R2 if l=='r' else T[('a' if l[0]=='n' else 'c',)+l[1:]]
def linv(l): return l if l=='r' else l[:3]+(4-l[3],)
def winv(w): return [linv(l) for l in reversed(w)]
def act(w,q):
    for l in w: q=loc(l)[q]
    return q
base={}
for b in(1,-1):
    W=[('c',1,b,1),('n',0,1,2),('c',1,b,3),'r']*2
    g=[act(W,q) for q in range(48)]; mvd=[q for q in range(48) if g[q]!=q]
    assert len(mvd)==3; t=(mvd[0],g[mvd[0]],g[g[mvd[0]]]); assert len({cl[q] for q in t})==1
    base[cl[t[0]]]=(W,t)
assert set(base)=={0,1}
# conjugation: orbit of the ordered triple under the letters must be all ordered triples
path={}
for o,(W,t) in base.items():
    par={t:None};dq=deque([t])
    while dq:
        u=dq.popleft()
        for l in LET:
            g=loc(l); v=(g[u[0]],g[u[1]],g[u[2]])
            if v not in par: par[v]=(u,l);dq.append(v)
    assert len(par)==24*23*22; path[o]=par
print('basic commutators are 3-cycles, conjugates give all ordered 3-cycles of both clusters: ok')
def cyc3(t):   # word moving t0->t1->t2->t0
    o=cl[t[0]];u=[];x=t
    while path[o][x]: x,l=path[o][x];u.append(l)
    u.reverse(); return winv(u)+base[o][0]+u
def word(s,s2):
    s=list(s);w=[]
    while s!=s2:
        q=next(q for q in range(48) if s[q]!=s2[q])
        q1=next(p for p in range(48) if cl[p]==cl[q] and s[p]==s2[q] and s[p]!=s2[p])
        z=next(p for p in range(48) if cl[p]==cl[q] and p not in(q,q1) and s[p]==s[q])
        w+=cyc3((q1,q,z)); s[q],s[z],s[q1]=s[q1],s[q],s[z]
    return w
# ---------- omega^2 construction on the truncation rows 1..N
N=5; rows=range(1,N+1); C=cells(rows); idx={v:n for n,v in enumerate(C)}
import numpy as np
cache={}
def tw(i,a,p):
    if (i,a,p) not in cache:
        t=np.array(twist(C,idx,i,a,p)); inv=np.empty_like(t); inv[t]=np.arange(len(t)); cache[i,a,p]=inv
    return cache[i,a,p]
def rgood():
    X=random.sample([q for q in range(48) if cl[q]==0],8);Y=random.sample([q for q in range(48) if cl[q]==1],8)
    s=col1(0,X);s.update(col1(1,Y)); assert good(s); return [s[q] for q in range(48)]
pal=[solved]+[rgood() for _ in range(3)]
code={g:n for n,g in enumerate(COL)}
sol=np.array([code[(next(j for j in AX if abs(v[j])==INF),max(v)==INF)] for v in C])
P={(a,c):random.randrange(1,4) for a in rows for c in rows if a<c}
def emb(a,c,q): return idx[tuple((1 if t>0 else -1)*{A_:a,C_:c,INF:INF}[abs(t)] for t in Q[q])]
f=sol.copy()
for (a,c),k in P.items():
    for q in range(48): f[emb(a,c,q)]=code[pal[k][q]]
mx=np.array([max(abs(t) for t in v if abs(t)!=INF) for v in C])
def run(g0,p0,g1,p1):
    g=g0.copy();cnt=0
    for n in rows:
        done=mx<n; assert (g[done]==g1[done]).all()
        for h in {(p0(n,c),p1(n,c)) for c in rows if c>n}:
            H=[c for c in rows if c>n and (p0(n,c),p1(n,c))==h]
            for l in word(pal[h[0]],pal[h[1]]):
                seq=[(0,INF,2)] if l=='r' else [(l[1],l[2]*n,l[3])] if l[0]=='n' else [(l[1],l[2]*c,l[3]) for c in H]
                for t in seq:
                    g=g[tw(*t)];cnt+=1
                    assert (g[done]==g1[done]).all()      # finished cells never change colour
        for (a,c) in P:                                   # after stage n: final for a<=n, initial for a>n
            for q in range(48):
                e=emb(a,c,q); assert g[e]==(g1 if a<=n else g0)[e]
        oth=np.array([len({abs(t) for t in v})<3 or 0 in v for v in C]); assert (g[oth]==g1[oth]).all()
    assert (g==g1).all(); return cnt
print('scramble solved->f, twists:',run(sol,lambda a,c:0,f,lambda a,c:P[a,c]))
print('solve f->solved, twists:',run(f,lambda a,c:P[a,c],sol,lambda a,c:0))
# conventions of the paper: Tx(a,b,+inf)=(a,-inf,b), Tx(a,-inf,g)=(a,-g,-inf), Tx(+inf,a,b)=(+inf,-b,a)
assert rot(0,(5,7,INF))==(5,-INF,7) and rot(0,(5,-INF,7))==(5,-7,-INF) and rot(0,(INF,5,7))==(INF,-7,5)
print('ALL OK')
