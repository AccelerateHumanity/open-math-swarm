# N=5 flag SDP + optimality conditions of a minimiser (degree regularity, second variation)
import itertools as I, numpy as np, sys, cvxpy as cp, scipy.sparse as sp
from collections import defaultdict
from flag5 import *
def fromcode(code):
    T=trip(5); return tuple(0 if d==0 else T[t][d-1]+1 for t in range(10) for d in [(code>>(2*(9-t)))&3])
MODE=sys.argv[1]  # real | plain (plain: only acute/obtuse hypergraph, K4-free)
if MODE=='real': G5=[fromcode(int(l.split()[0])) for l in open('/root/lab/tmp/A/e5.txt')]; G4=A4
ob=lambda s,n,t: s[trip(n).index(tuple(sorted(t)))]>0
if MODE=='plain':
    def hc(n):
        T=trip(n); seen=set(); R=[]
        for m in range(1<<len(T)):
            s=tuple(m>>i&1 for i in range(len(T)))
            if any(sum(s[T.index(t)] for t in I.combinations(q,3))==0 for q in I.combinations(range(n),4)): continue
            if s in seen: continue
            R.append(s)
            for p in I.permutations(range(n)):
                r=[0]*len(T)
                for i,t in enumerate(T): r[T.index(tuple(sorted(p[v] for v in t)))]=s[i]
                seen.add(tuple(r))
        return R
    G5=hc(5);G4=hc(4)
    def sub(s,n,V):
        T=trip(n); return tuple(s[T.index(tuple(sorted(V[a] for a in t)))] for t in trip(len(V)))
def collect(G,n,fn):
    fi={}; M=[]
    for s in G:
        d=defaultdict(float); c=0
        for p in I.permutations(range(n)):
            c+=1
            for (key,w) in fn(s,p): 
                d[tuple(fi.setdefault(k,len(fi)) for k in key)]+=w
        M.append({k:v/c for k,v in d.items()})
    return fi,M
blocks=[]
def std3(sig):
    def fn(s,p):
        if sub(s,5,p[:3])!=sig: return []
        return [((sub(s,5,p[:4]),sub(s,5,p[:3]+(p[4],))),1.)]
    return fn
def f1(s,v,a,b): return min(sub(s,5,(v,a,b)),sub(s,5,(v,b,a)))
blocks.append(collect(G5,5,lambda s,p:[((f1(s,p[0],p[1],p[2]),f1(s,p[0],p[3],p[4])),1.)]))
for sig in [(0,),(1,)]: blocks.append(collect(G5,5,std3(sig)))
print('types',len(G5),'blocks',[len(b[0]) for b in blocks])
# second variation: roots 0,1 ; u=2,v=3,w=4
fi2,MD=collect(G5,5,lambda s,p:[((sub(s,5,(p[0],p[1],p[2])),sub(s,5,(p[0],p[1],p[3]))),1.*ob(s,5,p[2:5]))])
key2=list(fi2)
def coll_fixed(G,n,fn,fi):
    fi=dict(fi); M=[]
    for s in G:
        d=defaultdict(float);c=0
        for p in I.permutations(range(n)):
            c+=1
            for key,w in fn(s,p): d[tuple(fi[k] for k in key)]+=w
        M.append({k:v/c for k,v in d.items()})
    return M
f2n=lambda n:(lambda s,p:[((sub(s,n,(p[0],p[1],p[2])),sub(s,n,(p[0],p[1],p[3]))),1.)])
M1=coll_fixed(G5,5,f2n(5),fi2); M14=coll_fixed(G4,4,f2n(4),fi2)
# degree multipliers: f(v;a,b), d on (c,e)
g1=lambda n:(lambda s,p:[((min(sub(s,n,(p[0],p[1],p[2])),sub(s,n,(p[0],p[2],p[1]))),),1.)])
fi1,F1=collect(G5,5,g1(5)); F14=coll_fixed(G4,4,g1(4),fi1)
Fd=coll_fixed(G5,5,lambda s,p:[((min(sub(s,5,(p[0],p[1],p[2])),sub(s,5,(p[0],p[2],p[1]))),),1.*ob(s,5,(p[0],p[3],p[4])))],fi1)
def mat(M,n,k):
    R=[];C=[];V=[]
    for g,d in enumerate(M):
        for key,v in d.items(): R.append(g);C.append(key[0]+(n*key[1] if k==2 else 0));V.append(v)
    return sp.csr_matrix((V,(R,C)),shape=(len(M),n**k))
o5=np.array([np.mean([x>0 for x in s]) for s in G5])
n2=len(fi2);n1=len(fi1);print('n1',n1,'n2',n2)
S=[mat(M,len(f),2) for f,M in blocks]; MD_=mat(MD,n2,2);M1_=mat(M1,n2,2);M14_=mat(M14,n2,2);F1_=mat(F1,n1,1);F14_=mat(F14,n1,1);Fd_=mat(Fd,n1,1)
def solve(lam,deg=True,sec=True,cap=100):
    Q=[cp.Variable((len(f),)*2,PSD=True) for f,_ in blocks]; Z=cp.Variable((n2,n2),PSD=True); c=cp.Variable(n1); b=cp.Variable(nonneg=True); s=cp.Variable()
    ex=b*(o5-lam)-s-sum(A@cp.vec(q,order='F') for A,q in zip(S,Q)); br=b*np.ones(len(G4))
    con=[b<=cap]
    if sec: ex=ex-(MD_-lam*M1_)@cp.vec(Z,order='F'); br=br-M14_@cp.vec(Z,order='F')
    if deg: con.append(cp.abs(c)<=cap); ex=ex-(Fd_-lam*F1_)@c; br=br-F14_@c
    pr=cp.Problem(cp.Maximize(s),con+[ex>=0,br>=1]); pr.solve(solver=cp.CLARABEL); return s.value,b.value,pr.status
if __name__=="__main__":
    for deg,sec in ((0,0),(1,0),(0,1),(1,1)):
        lo,hi=.40,.50
        for _ in range(11):
            m=(lo+hi)/2; r=solve(m,deg,sec)
            if r[0] is not None and r[0]>1e-6: lo=m
            else: hi=m
        print('deg',deg,'second',sec,'bound',lo,r,flush=True)
