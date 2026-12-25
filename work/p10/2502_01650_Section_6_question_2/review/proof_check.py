"""Independent check for the PROOF review (no code shared with search.py / emit.py).
1. finite facts, with the word lists parsed out of solution.lean;
2. end-to-end run of the construction by literal layer turns on layers 0,+-1..+-N,+-oo, for random standard targets.
A word is a list of letters (axis, layer), first letter applied first. INF codes the face layers."""
import re, itertools, random, sys, os
import numpy as np
INF=99
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','solution.lean')).read()
def lay(s):
    if s=='.center': return 0
    m=re.match(r'\.face (\w+)$',s)
    if m: return INF if m[1]=='true' else -INF
    m=re.match(r'\.slice (\w+) (\d)$',s); return (1 if m[1]=='true' else -1)*(int(m[2])+1)
def words(name):
    t=src[src.index('def '+name+' '):]; t=t[t.index(':=')+2:]; d=0
    for k,ch in enumerate(t):
        d+=(ch=='[')-(ch==']')
        if ch==']' and d==0: break
    t=t[:k+1]; out=[]
    for m in re.finditer(r'\[([^\[\]]*)\]',t):
        out.append([('xyz'.index(a),lay(b)) for a,b in re.findall(r'\(\.(\w), ([^)]*)\)',m[1])])
    return out
def rot(i,c):
    x,y,z=c; return [(x,-z,y),(z,y,-x),(-y,x,z)][i]
class Cube:
    def __init__(s,n):
        L=[0]+[e*k for k in range(1,n+1) for e in(1,-1)]
        s.cells=[c for c in itertools.product(L+[INF,-INF],repeat=3) if sum(abs(v)==INF for v in c)==1]
        s.ix={c:k for k,c in enumerate(s.cells)}
        s.T={(i,l):np.array([s.ix[rot(i,c)] if c[i]==l else k for k,c in enumerate(s.cells)]) for i in range(3) for l in L+[INF,-INF]}
    def perm(s,w):
        p=np.arange(len(s.cells))
        for l in w: p=s.T[l][p]
        return p
    def orbit(s,c):
        S={c};st=[c]
        while st:
            k=st.pop()
            for p in s.T.values():
                d=int(p[k])
                if d not in S: S.add(d);st.append(d)
        return S
def iw(w): return [l for l in reversed(w) for _ in range(3)]
def comm(u,v): return iw(v)+iw(u)+v+u          # permutation u v u^-1 v^-1
def conj(h,v): return iw(h)+v+h                # permutation h v h^-1
def cyc(p):
    s=[k for k in range(len(p)) if p[k]!=k]
    return len(s)==3 and p[p[p[s[0]]]]==s[0]
F=(0,INF)
dW=comm([(0,1)],conj([(1,INF)],[(0,-1)]))
cW=comm(conj([(0,0)],[(1,1)]),conj([(2,0),(1,INF)],[(1,1)]))
sW=comm([(0,1)],[(1,2)]); pV=comm([(1,1)],[(0,-2)]); nV=comm([(2,-1)],[(0,2)])
pW=comm(pV,conj([F],sW)); nW=comm(nV,conj([F],sW))
Q1,Q2=Cube(1),Cube(2)
data={}
for nm,Q,W,abc,wl in (('diag',Q1,dW,[(1,-1,INF),(-1,-1,INF),(1,INF,1)],'diagWords'),('cross',Q1,cW,[(0,1,-INF),(0,INF,1),(-INF,1,0)],'crossWords'),
    ('pos',Q2,pW,[(1,2,INF),(INF,1,2),(-2,-INF,1)],'posWords'),('neg',Q2,nW,[(1,2,-INF),(-INF,2,-1),(2,1,INF)],'negWords')):
    p=Q.perm(W); A,B,C=[Q.ix[c] for c in abc]
    assert cyc(p) and p[A]==B and p[B]==C and p[C]==A
    orb=Q.orbit(A); assert len(orb)==24 and {A,B,C}<=orb
    h={}
    for w in words(wl):
        if nm in('pos','neg'):
            assert all(l[1]!=0 and abs(l[1])!=INF for l in w); hh=conj(w,sW)
        else: hh=w
        q=Q.perm(hh); assert q[A]==A and q[B]==B
        h.setdefault(int(q[C]),w)
    if nm in('pos','neg'): h[C]=None
    assert set(h)==orb-{A,B}, (nm,len(h))
    data[nm]=(Q,A,B,C,orb,h); print(nm,'3-cycle ok; conjugators reach all',len(h),'third cells; cluster size',len(orb))
assert data['pos'][4].isdisjoint(data['neg'][4])
# commutator trivial if only one kind of letter is present / slice twists commute with the negation of the infinite coordinate
iota=np.array([Q2.ix[tuple(-v if abs(v)==INF else v for v in c)] for c in Q2.cells])
for (i,l),p in Q2.T.items():
    same=(p[iota]==iota[p]).all(); assert same or abs(l)==INF
print('slices commute with iota; faces do not:',not (Q2.T[F][iota]==iota[Q2.T[F]]).all())
def colour(c):
    k=[abs(v)==INF for v in c].index(True); return 2*k+(c[k]>0)
# decompose a permutation of a cluster (dict) into generators (A B X)^{+-1}; product convention: later in list applied later
def gens3(x,y,z,A,B):
    """word in generators for the cycle x->y->z->x, found from the identities in cyc_all"""
    def inv(w): return [(X,-e) for X,e in reversed(w)]
    if B==x or B==y or B==z:
        while x!=B: x,y,z=y,z,x
        if y==A: return inv([(z,1)])     # (B A z)=(A z B)... = (z A B)-type -> inverse of (A B z)
        if z==A: return [(y,1)]            # (B y A)=(A B y)
        # (B y z) = c_y (A B z) c_y^{-1}, c_y=(A B y): A->B, B->y
        return [(y,-1),(z,1),(y,1)]
    # (x y z) with none = B: conjugate (B x z)?: sigma=(B x y): B->x,x->y ; sigma (B x z) sigma^-1=(x y z)
    s=gens3(B,x,y,A,B); return inv(s)+gens3(B,x,z,A,B)+s
def tocyc(n,A,B,w):
    p=np.arange(n)
    for X,e in w:
        q=np.arange(n)
        if e==1: q[A],q[B],q[X]=B,X,A
        else: q[B],q[X],q[A]=A,B,X
        p=q[p]
    return p
rng=random.Random(1)
for nm,(Q,A,B,C,orb,h) in data.items():
    for x,y,z in itertools.permutations(sorted(orb),3):
        p=tocyc(len(Q.cells),A,B,gens3(x,y,z,A,B))
        assert p[x]==y and p[y]==z and p[z]==x and (p!=np.arange(len(p))).sum()==3
print('all 3-cycles generated by the (A B X)')
def plan(f,g,nm):
    """f,g colour dicts on the cluster: list of generators carrying f to g (balance)"""
    Q,A,B,C,orb,h=data[nm]; f=dict(f); out=[]
    while True:
        bad=[p for p in orb if f[p]!=g[p]]
        if not bad: return out
        p=bad[0]; q=next(q for q in orb if f[q]==g[p]!=g[q]); r=next(r for r in orb if f[r]==f[p] and r!=p)
        # tau=(p q r), new f = f o tau, i.e. act by tau^{-1}=(r q p)
        out+=gens3(r,q,p,A,B); f[p],f[q],f[r]=f[q],f[r],f[p]; assert len([1 for x in orb if f[x]!=g[x]])<len(bad)
def run(N,seed):
    rng=random.Random(seed); Q=Cube(N); n=len(Q.cells); f=np.array([colour(c) for c in Q.cells])
    # random standard target: center by random centre turns, other clusters by random shuffles of four of each colour
    g=np.full(n,-1); state=[f]; turns=[0]
    def turn(i,ls):
        T=np.arange(n)
        for l in ls: T=Q.T[(i,l)][T]
        new=np.empty(n,int); new[T]=state[0]
        ch=new!=state[0]; state[0]=new; turns[0]+=len(ls); return T!=np.arange(n)
    cw=[(rng.randrange(3),0) for _ in range(6)]
    pc=Q.perm(cw); cen=[k for k,c in enumerate(Q.cells) if c.count(0)==2]
    for k in cen: g[pc[k]]=f[k]
    for k in range(n):
        if g[k]<0:
            o=sorted(Q.orbit(k)); assert len(o)==24; col=[x//4 for x in range(24)]; rng.shuffle(col); g[o]=col
    for i,l in cw: turn(i,[l])
    # step 1
    emb1=lambda b:np.array([Q.ix[tuple(v*b if abs(v)==1 else v for v in c)] for c in Q1.cells])
    E1={b:emb1(b) for b in range(1,N+1)}
    for nm,W in(('cross',cW),('diag',dW)):
        pl={b:plan({k:state[0][E1[b][k]] for k in data[nm][4]},{k:g[E1[b][k]] for k in data[nm][4]},nm) for b in E1}
        for t in range(max(map(len,pl.values()))):
            for X in sorted({p[t] for p in pl.values() if len(p)>t}):
                E=[b for b,p in pl.items() if len(p)>t and p[t]==X]
                w=conj(data[nm][5][X[0]],W); w=w if X[1]==1 else iw(w)
                for i,l in w: turn(i,[l] if l in(0,INF,-INF) else [l*b for b in E])
    done=[k for k,c in enumerate(Q.cells) if 0 in c or len({abs(v) for v in c})==2]
    assert (state[0][done]==g[done]).all()
    # step 2/3
    prs=[(a,b) for a in range(1,N+1) for b in range(a+1,N+1)]
    E2={(a,b):np.array([Q.ix[tuple({1:a,2:b,0:0,INF:INF}[abs(v)]*(1 if v>=0 else -1) for v in c)] for c in Q2.cells]) for a,b in prs}
    maxidx=np.array([max([abs(v) for v in c if abs(v)!=INF]) for c in Q.cells])
    def phase(fam):   # fam: pair -> word built from slice letters (element of K)
        before=state[0].copy()
        for a in range(1,N+1):
            row={b:fam[(a,b)] for b in range(a+1,N+1) if fam.get((a,b))}
            for w in {tuple(w) for w in row.values()}:
                Xs=[b for b in row if tuple(row[b])==w]
                for i,l in w:
                    mv=turn(i,[l//abs(l)*a] if abs(l)==1 else [l//abs(l)*b for b in Xs])
                    assert not mv[maxidx<a].any()    # the core is never touched
        for (a,b) in prs:
            w=fam.get((a,b),[]); p=Q2.perm(w); new=np.empty(len(p),int); new[p]=before[E2[(a,b)]]
            assert (state[0][E2[(a,b)]]==new).all()
        assert (state[0][done]==before[done]).all()
    nph=0
    for nm,V in(('pos',pV),('neg',nV)):
        pl={j:plan({k:state[0][E2[j][k]] for k in data[nm][4]},{k:g[E2[j][k]] for k in data[nm][4]},nm) for j in prs}
        for t in range(max(map(len,pl.values()))):
            cur={j:p[t] for j,p in pl.items() if len(p)>t}
            hh={j:(conj(data[nm][5][X],sW) if data[nm][5][X] is not None else []) for j,(X,e) in cur.items()}
            pos=[j for j in cur if cur[j][1]==1]; 
            # base=V U V^-1 U^-1, U=F D F^-1; inverse = U V U^-1 V^-1
            phase({j:iw(hh[j]) for j in cur}); D=sW
            # factors, applied first to last
            def slot(p,m): phase({j:(p if cur[j][1]==1 else m) for j in cur if (p if cur[j][1]==1 else m)})
            def fslot(p,m):
                for _ in range(3): turn(0,[INF])
                slot(p,m); turn(0,[INF])
            fslot(iw(D),[]); slot(iw(V),iw(V)); fslot(D,iw(D)); slot(V,V); fslot([],D)
            phase({j:hh[j] for j in cur}); nph+=7
    assert (state[0]==g).all(); print('N',N,'seed',seed,'target reached;',n,'cells,',turns[0],'layer quarter turns,',nph,'slice phases')
for N,s in((2,0),(3,1),(4,2),(5,3)): run(N,s); sys.stdout.flush()
# remark (even cube): diagonal cell triples reachable without layer 0
Q,A,B,C,orb,h=data['diag']; S={(A,B,C)};st=[(A,B,C)]; P=[p for (i,l),p in Q.T.items() if l!=0]
while st:
    t=st.pop()
    for p in P:
        u=tuple(int(p[a]) for a in t)
        if u not in S:S.add(u);st.append(u)
print('diag triples without layer 0:',len(S),24*23*22)
