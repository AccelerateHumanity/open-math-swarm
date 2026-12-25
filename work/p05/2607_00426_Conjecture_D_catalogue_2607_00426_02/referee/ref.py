# Independent check: build B_w by the recipe of Section 5 (exact arithmetic over Q[v,1/v]),
# working with full PBW expansions sum X_m H_x moved from the LEFT (check.py recurses from the right).
import sys
from fractions import Fraction as F
from collections import defaultdict
C={'A2':[[2,-1],[-1,2]],'B2':[[2,-2],[-1,2]],'G2':[[2,-1],[-3,2]],'A3':[[2,-1,0],[-1,2,-1],[0,-1,2]],
 'B3':[[2,-1,0],[-1,2,-2],[0,-1,2]],'C3':[[2,-1,0],[-1,2,-1],[0,-2,2]]}
t,L=sys.argv[1],int(sys.argv[2]); c=C[t]; n=len(c); R=range(n)
# roots in simple-root coords with coroots in simple-coroot coords
pr={(tuple(int(i==j) for j in R),)*2 for i in R}
while 1:
    new=set(pr)
    for r,k in pr:
        for i in R:
            a=sum(r[j]*c[j][i] for j in R); b=sum(k[j]*c[i][j] for j in R)
            r2=list(r);r2[i]-=a;k2=list(k);k2[i]-=b;new.add((tuple(r2),tuple(k2)))
    if new==pr:break
    pr=new
pos=[p for p in pr if min(p[0])>=0]; N=len(pos)
wt=lambda r:tuple(sum(r[i]*c[i][j] for i in R) for j in R)
hi=max(pos,key=lambda p:sum(p[0]))
rt=[tuple(c[i]) for i in R]+[tuple(-x for x in wt(hi[0]))]
co=[tuple(int(i==j) for j in R) for i in R]+[tuple(-x for x in hi[1])]
pair=lambda l,k:sum(a*b for a,b in zip(l,k))
sh=lambda l,j,r:tuple(a+j*b for a,b in zip(l,r))
fin=lambda s,l:sh(l,-pair(l,co[s]),rt[s])
# W_aff elements: images of an interior alcove point p under x^-1 -> use action on coweight space.
# point y in simple-coroot coords (rational); s_i(y)=y-<a_i,y>a_i^vee, s_0(y)=y-(<ah,y>-1)ah^vee
def act(s,y):
    m=sum(rt[s][j]*y[j] for j in R) if s<n else -sum(rt[n][j]*y[j] for j in R)-1
    k=co[s] if s<n else hi[1]
    return tuple(a-m*b for a,b in zip(y,k))
import itertools
# interior point: solve <a_i,p>=eps_i small, distinct
import sympy as sp
p=tuple(F(int(q.p),int(q.q)) for q in (sp.Matrix(c)**-1*sp.Matrix([sp.Rational(1,40+7*i) for i in R])))
# element x <-> x(p); left mult by s is act(s,.)
ln={p:0};word={p:()};lev=[[p]]
for d in range(L):
    nx=[]
    for y in lev[-1]:
        for s in range(n+1):
            z=act(s,y)
            if z not in ln: ln[z]=d+1;word[z]=(s,)+word[y];nx.append(z)
    lev.append(nx)
def padd(o,k,q,f=1):
    d=o.setdefault(k,{})
    for e,a in q.items():
        d[e]=d.get(e,0)+f*a
        if d[e]==0:del d[e]
    if not d:del o[k]
hb=lambda q:pm(q,{1:1,-1:-1})
def pm(a,b):
    r=defaultdict(int)
    for i,x in a.items():
        for j,y in b.items(): r[i+j]+=x*y
    return {i:x for i,x in r.items() if x}
def left(s,g): # H_s * sum X_m H_x q
    o={}
    for (m,x),q in g.items():
        sm=fin(s,m); y=act(s,x)
        padd(o,(sm,y),q)
        if ln[y]<ln[x]: padd(o,(sm,x),hb(q),-1)
        r=pair(m,co[s]); h=hb(q)
        if r>0:
            for j in range(1,r+1): padd(o,(sh(m,-j,rt[s]),x),h)
        else:
            for j in range(0,-r): padd(o,(sh(m,j,rt[s]),x),h,-1)
    return o
memo={}
def pbw(x,l):
    if x==p:return {(l,p):{0:1}}
    if (x,l) not in memo: memo[x,l]=left(word[x][0],pbw(act(word[x][0],x),l))
    return memo[x,l]
def div(q):
    q=dict(q);r={}
    while q:
        e=max(q);a=q[e];r[e-1]=a;del q[e];q[e-2]=q.get(e-2,0)+a
        if q[e-2]==0:del q[e-2]
        assert len(r)<300
    return r
dm={}
def d1(x,l):
    if (x,l) not in dm:
        o={}
        for (m,y),q in pbw(x,l).items(): padd(o,y,q)
        padd(o,x,{0:-1}); dm[x,l]={y:div(q) for y,q in o.items()}
        assert all(ln[y]<ln[x] for y in dm[x,l])
    return dm[x,l]
def dop(h,l):
    o={}
    for x,q in h.items():
        for y,r in d1(x,l).items(): padd(o,y,pm(q,r))
    return o
plus=[x for lv in lev for x in lv if all(ln.get(act(s,x),10**9)>ln[x] for s in R)]
W=len([x for x in ln if all(s<n for s in word[x])])
w0=[x for x in ln if all(s<n for s in word[x]) and ln[x]==N][0]
fund=[tuple(int(i==j) for j in R) for i in R]
B={};cnt=0
for z in plus:
    if ln[z]+N>L: continue
    y=z
    for s in reversed(word[w0]): y=act(s,y)
    assert ln[y]==ln[z]+N
    h={y:{0:F(1)}}
    for r,_ in pos:
        l=wt(r)
        for s in word[z]: l=fin(s,l)      # zbar^-1 (b)
        h=dop(h,l)
    h={x:{e:a/W for e,a in q.items()} for x,q in h.items()}
    assert h[z]=={0:1},(word[z],h.get(z))
    assert all(not dop(h,f) for f in fund),"b_z not in B"
    for z2 in plus:
        if z2!=z and z2 in h:
            assert ln[z2]<ln[z]
            q=dict(h[z2])  # copy: padd changes h[z2]
            for x,r in B[z2].items(): padd(h,x,pm(q,r),-1)
    assert all(a.denominator==1 for q in h.values() for a in q.values()),'nonintegral'
    assert all(not dop(h,f) for f in fund),'not in B'
    assert max(ln[x] for x in h)==ln[z] and [x for x in plus if x in h]==[z]
    B[z]=h;cnt+=1
    if len(word[z])<=3: print(word[z],{word[x]:{e:int(a) for e,a in q.items()} for x,q in h.items()})
print(t,'|W|',W,'N',N,'B_w built and verified for',cnt,'elements w, all with l(w)<=',L-N,flush=True)
