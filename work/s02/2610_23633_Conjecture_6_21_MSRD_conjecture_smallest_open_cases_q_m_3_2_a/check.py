"""Independent check (hyperplane-based) of MSRD [(2,1^6),4]_{Q/q} systems.
Field F_Q = F_p[x]/(x^e + poly[e-1]x^{e-1}+...+poly[0]); element index = sum d_i p^i.
Usage: python3 check.py p e q poly0 ... [--sys w6 P R]   (verify one given system by full hyperplane scan)
       python3 check.py p e q poly0 ... --exhaust        (exhaustive search, normal form W = e1..e4,(1,1,1,1),w6)
"""
import sys, itertools
import numpy as np
args=sys.argv[1:]
p,e,q=int(args[0]),int(args[1]),int(args[2]); poly=[int(x) for x in args[3:3+e]]; rest=args[3+e:]
Q=p**e
def dg(a): return [(a//p**i)%p for i in range(e)]
def ug(d): return sum(int(d[i])*p**i for i in range(e))
def fmul(a,b):
    x,y=dg(a),dg(b); pr=[0]*(2*e-1)
    for i in range(e):
        for j in range(e): pr[i+j]+=x[i]*y[j]
    for k in range(2*e-2,e-1,-1):
        c=pr[k]; pr[k]=0
        for i in range(e): pr[k-e+i]-=c*poly[i]
    return ug([v%p for v in pr[:e]])
ADD=np.array([[ug([(x+y)%p for x,y in zip(dg(a),dg(b))]) for b in range(Q)] for a in range(Q)])
MUL=np.array([[fmul(a,b) for b in range(Q)] for a in range(Q)])
assert all(sorted(MUL[a][1:])==list(range(1,Q)) for a in range(1,Q)), "not a field"
INV=[0]+[int(np.where(MUL[a]==1)[0][0]) for a in range(1,Q)]
Fq=[c for c in range(Q) if (lambda c:(lambda f:f(f,c,q))(lambda f,x,k: x if k==1 else MUL[f(f,x,k-1)][c]))(c)==c]
assert len(Fq)==q
def normalize(v):
    for x in v:
        if x: iv=INV[x]; return tuple(int(MUL[y][iv]) for y in v)
pts=[v for v in itertools.product(range(Q),repeat=4) if any(v) and normalize(v)==v]
pid={v:i for i,v in enumerate(pts)}
A=np.array(pts)
# incidence: dot(h,x)==0
def dots(h):  # dot of vector h with all points
    s=np.zeros(len(pts),dtype=int)
    for i in range(4): s=ADD[s,MUL[h[i],A[:,i]]]
    return s
def vadd(u,v): return tuple(int(ADD[a][b]) for a,b in zip(u,v))
def smul(c,v): return tuple(int(MUL[c][a]) for a in v)
def Fq_span_points(P,R):
    """projective points of <P,R>_{F_q}"""
    S={pid[normalize(P)],pid[normalize(R)]}
    for c in Fq:
        if c: S.add(pid[normalize(vadd(P,smul(c,R)))])
    return S
def Uweight(P,R,h):
    """dim_Fq (U cap H) for U=<P,R>_Fq, by counting vectors"""
    cnt=0
    for a in Fq:
        for b in Fq:
            v=vadd(smul(a,P),smul(b,R))
            s=0
            for i in range(4): s=int(ADD[s][MUL[h[i]][v[i]]])
            if s==0: cnt+=1
    return {1:0,q:1,q*q:2}[cnt]
def full_check(blocks1,P,R):
    """max over all hyperplanes of the sum-rank system weight; also checks span."""
    mx=0
    for h in pts:
        w=sum(1 for b in blocks1 if sum(int(MUL[h[i]][b[i]]) for i in range(0))==0 and int(dots(h)[pid[normalize(b)]])==0)
        w+=Uweight(P,R,h); mx=max(mx,w)
    return mx
W5=[(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1),(1,1,1,1)]
if rest and rest[0]=='--sys':
    w6=tuple(int(x) for x in rest[1].split(',')); P=tuple(int(x) for x in rest[2].split(',')); R=tuple(int(x) for x in rest[3].split(','))
    blocks1=W5+[w6]
    # incidence via dots over points list: hyperplane h contains b iff h.b=0; compute directly
    mx=0
    for h in pts:
        w=0
        for b in blocks1:
            s=0
            for i in range(4): s=int(ADD[s][MUL[h[i]][b[i]]])
            w+= (s==0)
        w+=Uweight(P,R,h); mx=max(mx,w)
    print("Q=%d q=%d max hyperplane weight = %d (MSRD iff <=3)"%(Q,q,mx))
    sys.exit()
# exhaustive
HP=pts  # hyperplanes indexed by dual vectors, same normalization
Inc=np.zeros((len(HP),len(pts)),dtype=bool)
for j,h in enumerate(HP): Inc[j]=(dots(h)==0)
# all sublines as frozensets of point ids
subl=set()
for i in range(len(pts)):
    for j in range(i+1,len(pts)):
        for lam in range(1,Q):
            subl.add(frozenset(Fq_span_points(pts[i],smul(lam,pts[j]))))
subl=[sorted(s) for s in subl]
print("Q=%d q=%d points=%d sublines=%d"%(Q,q,len(pts),len(subl)))
SL=np.array(subl)
total=0; arcs=0
for w6 in pts:
    Wids=[pid[w] for w in W5]+[pid[w6]]
    if len(set(Wids))<6: continue
    c=Inc[:,Wids].sum(axis=1)
    if c.max()>3: continue   # some hyperplane contains 4 of W -> not an arc
    arcs+=1
    # weight of a hyperplane = c + dim(U cap H); dim(U cap H) = 0,1,2 according to #subline points in H = 0,1,q+1
    for st in range(0,len(SL),20000):
        k=Inc[:,SL[st:st+20000]].sum(axis=2)   # hyperplanes x sublines: number of subline points in H
        dimU=np.where(k==0,0,np.where(k==1,1,2))
        wt=(c[:,None]+dimU).max(axis=0)
        total+=int((wt<=3).sum())
print("6-arcs:",arcs," MSRD systems found:",total)
