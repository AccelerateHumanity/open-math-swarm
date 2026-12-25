# decision tree whose leaves are matchings with multiplicities that are LINEAR forms in the weights
import sys
from bcase import *
import numpy as np, random, json
import tree as TR
U=TR.U; ix=TR.ix; n=TR.n
def pieces(ct):
    """reduce certificate to support U, enumerate basic solutions: dict pair->form(tuple over U)"""
    F,zu,H=ct
    F=[p for p in F if p[0] in ix and p[1] in ix]
    res=[]
    if not F: return res
    for r in range(1,len(F)+1):
        for Fs in itertools.combinations(F,r):
            verts=sorted({x for p in Fs for x in p})
            need={z for p in Fs for z in dual[p] if z in ix}
            S=need&set(verts); Z=need-set(verts)
            if len(S)>r: continue
            for ex in itertools.combinations([v for v in verts if v not in S],r-len(S)):
                T=sorted(S|set(ex))
                Mx=np.array([[1.0 if t in p else 0 for p in Fs] for t in T])
                if abs(np.linalg.det(Mx))<.5: continue
                inv=np.rint(np.linalg.inv(Mx)); assert (inv@Mx==np.eye(r)).all()
                forms=np.zeros((r,n))
                for j,t in enumerate(T): forms[:,ix[t]]=inv[:,j]
                conds=set(); ok=True
                def ge(a):
                    if (a<0).any(): conds.add(('ge',tuple(a)))
                for f in forms: ge(f)
                for v in verts:
                    if v not in T:
                        a=-sum(forms[i] for i in range(r) if v in Fs[i]); a[ix[v]]+=1; ge(a)
                for z in Z:
                    a=np.zeros(n);a[ix[z]]=-1; ge(a)
                conds.add(('gt',tuple(forms.sum(0))))
                D=tuple((p[0],p[1],tuple(int(q) for q in forms[i])) for i,p in enumerate(Fs))
                res.append((frozenset(conds),D))
    return res
cands={}
for i,ct in items(reps):
    for c,D in pieces(ct):
        if c not in cands: cands[c]=('D',D)
# keep only minimal condition sets
print('raw',len(cands))
ind=[]
for m in range(1,1<<n):
    A=[U[i] for i in range(n) if m>>i&1]
    if all(not adj(x,y) for x in A for y in A if x<y) and all(any(adj(x,z) for x in A) for z in U if z not in A): ind.append(A)
for A in ind: cands[frozenset([('ge',tuple(TR.vec([(x,1 if x in A else -1) for x in U])))])]=('A',tuple(A))
sets=sorted(cands,key=len); keep=[]
for s in sets:
    if not any(k<s for k in keep): keep.append(s)
print('kept',len(keep))
TR.allconds=sorted({c for s in keep for c in s}); cid={c:i for i,c in enumerate(TR.allconds)}
TR.CM=np.array([c[1] for c in TR.allconds]); TR.kind=np.array([c[0]=='gt' for c in TR.allconds])
TR.CL=[(sorted(cid[c] for c in s),cands[s]) for s in keep]
TR.INC=np.zeros((len(keep),len(TR.allconds)),bool)
for i,(s,_) in enumerate(TR.CL): TR.INC[i,s]=True
print('atoms',len(TR.allconds),flush=True)
# symmetry of the Groetzsch graph: automorphisms preserving S5 setwise
sym=[g for g in auts if {g[x] for x in S5}==set(S5)]
five=[x for x in R if x!=10]
fix=[g for g in sym if g[4]==4]; g=[g for g in fix if any(g[x]!=x for x in V)][0]
mv=[(x,g[x]) for x in five if x<g[x]]; print('stabiliser reflection',g,mv)
rows=[(4,x) for x in five[1:]]+[mv[0]]; print(rows)
assert all(any(g[4]==x for g in sym) for x in five)
if __name__=='__main__':
    sys.setrecursionlimit(10000); TR.BEAM=int(sys.argv[3]); TR.rnd=random.Random(int(sys.argv[1]))
    A=np.array([TR.vec([(x,1),(y,-1)]) for x,y in rows]); b=np.zeros(len(rows))
    x0=TR.feas_point(A,b).x; t0=time.time(); best=None
    while time.time()-t0<float(sys.argv[2]):
        try: t,c=TR.build(A,b,np.zeros(len(TR.allconds),int),[x0],0)
        except AssertionError: continue
        if best is None or c<best[1]:
            best=(t,c); print(c,'depth',TR.depth(t),Counter((l[0],len(l[1])) for l in TR.leaves(t)),time.time()-t0,flush=True)
            json.dump({'rows':rows,'conds':[[c[0],c[1]] for c in TR.allconds],'tree':t},open(f'ltree{sys.argv[1]}.json','w'))
