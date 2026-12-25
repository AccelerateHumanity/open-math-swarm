"""Independent recheck (reviewer PROOF). Everything is recomputed from the definitions.
1. K4: rotation systems found by brute force among all vertexwise permutations of darts; all
   signatures; T(d,s)=(pi^{s l(e)} d^-1, s l(e)); orbits; bad/good/regular; reversal sanity check.
2. Flip lemma. 3. Hand proof table: triangle twists -> matching of spoke sides; vertex averages.
4. Diamond constants q, t_S, t_T."""
import itertools as I
from fractions import Fraction as F
from collections import Counter
V=range(4); D=[(a,b) for a in V for b in V if a!=b]; E=list(I.combinations(V,2))
ed=lambda d:(min(d),max(d))
def cyc(v):
    out=[]; N=[u for u in V if u!=v]
    for p in I.permutations(N):
        f=dict(zip(N,p)); x=f[N[0]]; o=[N[0]]
        while x!=N[0]: o.append(x); x=f[x]
        if len(o)==3: out.append(f)
    return out
C=[cyc(v) for v in V]; assert [len(c) for c in C]==[2]*4
def classify(f,l):
    inv=[{b:a for a,b in g.items()} for g in f]
    def T(x):
        (a,b),s=x; t=s*l[a,b] if a<b else s*l[b,a]
        return ((b,(f if t==1 else inv)[b][a]),t)
    orb={}
    for x in I.product(D,(1,-1)):
        if x in orb: continue
        o=[x];y=T(x)
        while y!=x:o.append(y);y=T(y)
        for y in o: orb[y]=x
    r={}
    for (a,b),s in orb:   # a walk never contains its own reverse
        assert orb[(a,b),s]!=orb[(b,a),-s*l[ed((a,b))]]
    for a,b in E:
        bad=any(orb[(a,b),s]==orb[(b,a),t] for s in(1,-1) for t in(1,-1)); good=any(orb[d,1]==orb[d,-1] for d in((a,b),(b,a)))
        assert not(bad and good); r[a,b]='B' if bad else 'G' if good else 'R'
    return r
perrot=[];tab={}
for r in I.product((0,1),repeat=4):
    c=Counter()
    for s in I.product((1,-1),repeat=6):
        k=classify([C[v][r[v]] for v in V],dict(zip(E,s))); tab[r,s]=k; c.update(k.values())
    perrot.append((c['B'],c['G'],c['R']))
print('K4 pairs',len(tab),'(bad,good,regular) total for each rotation system:',set(perrot),'E[bad]=',F(sum(p[0] for p in perrot),len(tab)))
for (r,s),k in tab.items():
    s2=tuple(x*(-1)**(r[a]+r[b]) for x,(a,b) in zip(s,E)); assert tab[(0,)*4,s2]==k
print('flip lemma holds for all pairs')
print('bad edges per signature histogram (one rotation):',sorted(Counter(list(tab[(0,)*4,s].values()).count('B') for s in I.product((1,-1),repeat=6)).items()))
# --- 3. sides of spoke i: (i,0)=side i, (i,1)=side i'.
def average(M):
    M=dict(M); tot=F(0)
    cor={}
    for i in range(3): cor[i,1]=((i+1)%3,0); cor[(i+1)%3,0]=(i,1)
    for t in I.product((0,1),repeat=3):
        tw=lambda x:(x[0],x[1]^t[x[0]]); m={tw(a):tw(b) for a,b in M.items()}
        comp={}; dr={}
        for x in cor:
            if x in comp: continue
            y=x
            while 1:
                comp[y]=x;dr[y]='out'; z=m[y];comp[z]=x;dr[z]='in'; y=cor[z]
                if y==x:break
        tot+=sum(comp[i,0]==comp[i,1] and dr[i,0]!=dr[i,1] for i in range(3))
    return tot/8
S=[(i,e) for i in range(3) for e in(0,1)]
def matchings(S):
    if not S: yield {}; return
    a=S[0]
    for b in S[1:]:
        for m in matchings([x for x in S if x not in(a,b)]): yield {**m,a:b,b:a}
J=lambda m:sum(m[i,0]==(i,1) for i in range(3))
print('vertex averages (j,avg): count',Counter((J(m),str(average(m))) for m in matchings(S)))
# triangle: edge i joins i,i+1, levels o(uter)/n(inner); spoke side (i,0)->edge i outer at i; (i,1)->edge i-1 outer at i
def tri(t):
    m={}
    for x in S:
        i,e=x; pos=(i,i if e==0 else (i-1)%3,0)  # vertex, edge, level
        while 1:
            v,k,h=pos; w=(k+1)%3 if v==k else k; h^=t[k]
            if h==0: m[x]=(w,1 if w!=k else 0); break
            pos=(w,(w if w!=k else (w-1)%3),1)
    return m
acc=F(0)
for t in I.product((0,1),repeat=3):
    m=tri(t); print('triangle twists',t,'matching',sorted({tuple(sorted(p)) for p in m.items()}),'j=',J(m)); acc+=average(m)/8
print('expected bad at a vertex',acc,'-> K4 total',acc*4/2)
# --- 4. diamond 01 02 12 13 23 with outer half-edges at 0 (left) and 3 (right)
DE=[(0,1),(0,2),(1,2),(1,3),(2,3)]
H=[[] for _ in V]
for e,(a,b) in enumerate(DE):H[a].append((e,0));H[b].append((e,1))
H[0].append(('L',0));H[3].append(('R',0))
cor={}
for h in H:
    for i in range(3): cor[h[i],1]=(h[(i+1)%3],0);cor[h[(i+1)%3],0]=(h[i],1)
OUT=[((o,0),s) for o in 'LR' for s in(0,1)]
def walk(t,outer):
    across=lambda f:((f[0][0],1-f[0][1]),1^f[1]^t[f[0][0]])
    comp={};dr={};pair={}
    for f0 in cor:
        if f0 in comp or f0[0][0] in 'LR' if isinstance(f0[0][0],str) else f0 in comp: continue
        f=f0
        while 1:
            comp[f]=f0;dr[f]=0;g=across(f);comp[g]=f0;dr[g]=1;f=cor[g]
            if f in OUT:
                f=cor[outer[f]]   # comes back in on the paired outer strand
            if f==f0:break
            if f in OUT: raise ValueError
    return sum(comp[(e,0),0]==comp[(e,0),1] and dr[(e,0),0]!=dr[(e,0),1] for e in range(5))
def typ(t):
    f=cor[OUT[0]]
    while f not in OUT:
        f=cor[((f[0][0],1-f[0][1]),1^f[1]^t[f[0][0]])]
    return f[0][0]=='R'
sy=lambda *p:{**dict(p),**{b:a for a,b in p}}
L0,L1,R0,R1=OUT
T5=list(I.product((0,1),repeat=5))
q=F(sum(map(typ,T5)),32); ts=F(sum(walk(t,sy((L0,L1),(R0,R1))) for t in T5),32)
tt=F(sum(walk(t,o) for t in T5 for o in(sy((L0,R0),(L1,R1)),sy((L0,R1),(L1,R0)))),64)
print('diamond q,tS,tT',q,ts,tt)
for k in(2,3,4):print('ring formula',k,k*(F(9,4)-F(9,16)*q**(k-1)), k*(1-q**k+(1-q**(k-1))*ts+q**(k-1)*tt))
