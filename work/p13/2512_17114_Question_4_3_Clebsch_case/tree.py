# decision tree for weights vanishing on the 5-cycle S5 (support inside the Groetzsch graph)
from bcase import *
import numpy as np, sys, random, json
from scipy.optimize import linprog
U=[x for x in V if x not in S5]; ix={x:i for i,x in enumerate(U)}; n=len(U)
def vec(d):
    v=np.zeros(n)
    for x,k in d: 
        if x in ix: v[ix[x]]+=k
    return v
# a condition is a vector a meaning a.c >= 0 ; its negation -a.c >= 1 (homogeneous, integers).  positivity: a.c>=1 -> ('p')
def simp(ct):
    """conditions of a certificate instance after setting S5 weights to 0; None if vacuous"""
    out=set()
    for k in cond(ct):
        if k[0]=='z':
            if k[1] in ix: out.add(('ge',tuple(vec([(k[1],-1)]))))
        elif k[0]=='h':
            a=vec([(x,-1) for x in k[1]]+[(x,1) for x in k[2]])
            if (a<0).any(): out.add(('ge',tuple(a)))
        elif k[0]=='n':
            a=vec([(x,1) for x in k[1]])
            if not a.any(): return None
            out.add(('gt',tuple(a)))
        else:
            for x in k[1]:
                if x not in ix: return None
                out.add(('gt',tuple(vec([(x,1)]))))
    return frozenset(out)
cands={}
for i,ct in items(reps):
    s=simp(ct)
    if s is not None and s not in cands: cands[s]=('cert',i,ct)
# trivial leaves: a clique of G (independent set of C) of at least half the weight
if '--clique' in sys.argv:
    ind=[]
    for m in range(1,1<<n):
        A=[U[i] for i in range(n) if m>>i&1]
        if all(not adj(x,y) for x in A for y in A if x<y) and all(any(adj(x,z) for x in A) for z in U if z not in A): ind.append(A)
    for A in ind: cands[frozenset([('ge',tuple(vec([(x,1 if x in A else -1) for x in U])))])]=('clique',tuple(A))
# two cliques: support in closed star or 4-cycle
for v in V:
    A=[x for x in U if x!=v and not adj(x,v)]
    cands.setdefault(frozenset(('ge',tuple(vec([(x,-1)]))) for x in A),('star',v))
for (x,y),d in dual.items():
    if x<y and x<min(d): cands.setdefault(frozenset(('ge',tuple(vec([(z,-1)]))) for z in U if z not in (x,y)+d),('cyc',(x,y)+d))
print('candidates',len(cands))
allconds=sorted({c for s in cands for c in s}); cid={c:i for i,c in enumerate(allconds)}
CM=np.array([c[1] for c in allconds]); kind=np.array([c[0]=='gt' for c in allconds])
CL=[(sorted(cid[c] for c in s),t) for s,t in cands.items()]
print('atoms',len(allconds))
INC=np.zeros((len(CL),len(allconds)),bool)
for i,(s,_) in enumerate(CL): INC[i,s]=True
def feas_point(A,b,obj=None):
    r=linprog(obj if obj is not None else np.zeros(n),A_ub=-A if len(A) else None,b_ub=-b if len(A) else None,bounds=[(0,None)]*n,method='highs')
    return r
def add(A,b,k,pos):
    a=CM[k]
    if kind[k]: row,rhs=((a,1) if pos else (-a,0))
    else: row,rhs=((a,0) if pos else (-a,1))
    return np.vstack([A,row]),np.append(b,rhs)
def feasible(A,b): return feas_point(A,b).status==0
class Node: pass
rnd=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 0)
def status(A,b,st,pts):
    """st: array 0 unknown,1 implied,-1 refuted ; use sample points to avoid LPs"""
    for k in range(len(allconds)): pass
def build(A,b,st,pts,depth):
    # pts: list of feasible points in the region (for quick refutation of implications)
    P=np.array(pts); val=P@CM.T
    T=np.where(kind,val>=1-1e-7,val>=-1e-7)        # truth of atoms at pts (gt: >=1 up to scaling)
    st=st.copy()
    canT=T.any(0); canF=(~T).any(0)
    order=list(range(len(CL)))
    ref=(st==-1); imp=(st==1)
    alive=~(INC&ref).any(1); unk=(INC&~imp).sum(1).astype(float)
    # check atoms lazily for the most promising certs
    best=None
    cand=sorted([i for i in range(len(CL)) if alive[i]],key=lambda i:(unk[i],rnd.random()))[:BEAM]
    newpts=list(pts)
    for i in cand:
        dead=False; u=[]
        for k in CL[i][0]:
            if st[k]==0:
                if not canF[k]:
                    A2,b2=add(A,b,k,False); r=feas_point(A2,b2,np.array([rnd.random() for _ in range(n)]))
                    if r.status!=0: st[k]=1
                    else: newpts.append(r.x); canF[k]=True
                if st[k]==0 and not canT[k]:
                    A2,b2=add(A,b,k,True); r=feas_point(A2,b2,np.array([rnd.random() for _ in range(n)]))
                    if r.status!=0: st[k]=-1
                    else: newpts.append(r.x); canT[k]=True
            if st[k]==-1: dead=True;break
            if st[k]==0: u.append(k)
        if dead: continue
        if not u: return ('leaf',CL[i][1]),1
        if best is None or len(u)<best[0]: best=(len(u),i,u)
        if best[0]==1 and rnd.random()<.2: break
    if best is None: 
        global BEAMF
        raise Exception('no cert')
    # choose the atom to split on, from best cert: the one shared by most small certs
    _,i,u=best
    w=np.zeros(len(allconds))
    for j in cand:
        uu=[k for k in CL[j][0] if st[k]!=1]
        if any(st[k]==-1 for k in uu): continue
        for k in uu: w[k]+=4.0**-len(uu)
    k=max(u,key=lambda k:w[k])
    ch=[];tot=0
    for pos in (True,False):
        A2,b2=add(A,b,k,pos)
        pp=[x for x in newpts if (CM[k]@x>=(1 if kind[k] else 0)-1e-7)==pos and (pos or kind[k] or CM[k]@x<=-1+1e-7)]
        pp=[x for x in pp if (A2@x>=b2-1e-7).all()]
        if not pp:
            r=feas_point(A2,b2); assert r.status==0; pp=[r.x]
        st2=st.copy(); st2[k]=1 if pos else -1
        c,t=build(A2,b2,st2,pp[-40:],depth+1); ch.append(c); tot+=t
    return ('split',k,ch[0],ch[1]),tot
def depth(t): return 0 if t[0]=='leaf' else 1+max(depth(t[2]),depth(t[3]))
def leaves(t): return [t[1]] if t[0]=='leaf' else leaves(t[2])+leaves(t[3])
if __name__=="__main__":
    BEAM=150
    sys.setrecursionlimit(10000)
    A=np.zeros((0,n)); b=np.zeros(0)
    if '--sym' in sys.argv:   # five-fold symmetry: r0-type vertex maximal among the five
        five=[x for x in R if x!=10]
        for x in five[1:]:
            A=np.vstack([A,vec([(five[0],1),(x,-1)])]); b=np.append(b,0)
    x0=feas_point(A,b).x
    t0=time.time(); best=None
    while time.time()-t0<float(sys.argv[2]):
        t,c=build(A,b,np.zeros(len(allconds),int),[x0],0)
        if best is None or c<best[1]:
            best=(t,c); print(c,'leaves depth',depth(t),Counter((l[0],l[1] if l[0]=='cert' else 0) for l in leaves(t)),time.time()-t0,flush=True)
    json.dump(best[0],open('tree%s.json'%('_c' if '--clique' in sys.argv else ''),'w'))
