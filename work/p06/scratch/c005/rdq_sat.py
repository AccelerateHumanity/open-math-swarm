# Search for a recursively differentiable quasigroup of order q:
# Latin square * such that (a,b) -> b*(a*b) is also a Latin square.
# Optional cyclic automorphism: elements Z_m (+ infinity points), x->x+1 automorphism.
import sys, itertools
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
q=int(sys.argv[1]); inf=int(sys.argv[2]) if len(sys.argv)>2 else -1  # inf=-1: no symmetry; else number of fixed points
solvername=sys.argv[3] if len(sys.argv)>3 else 'cadical153'
seed=int(sys.argv[4]) if len(sys.argv)>4 else 0
top=[0]
def new():
    top[0]+=1; return top[0]
if inf<0:
    def act(e): return e
    m=None
else:
    m=q-inf
    def sh(e): return (e+1)%m if e<m else e
X={}
def xv(a,b,c):
    k=(a,b,c)
    if inf>=0:
        # canonical rep: shift so that first non-inf coordinate is 0
        t=(a,b,c)
        for e in t:
            if e<m:
                s=(-e)%m; break
        else: s=0
        k=tuple(((e+s)%m if e<m else e) for e in t)
    if k not in X: X[k]=new()
    return X[k]
Y={}
def yv(a,b,c): return xv(a,b,c) if False else Y.setdefault((a,b,c),None) or Y.__setitem__((a,b,c),new()) or Y[(a,b,c)]
cls=[]
R=range(q)
def exactly_one(lits):
    lits=list(set(lits))
    cls.append(lits)
    for i in range(len(lits)):
        for j in range(i+1,len(lits)):
            cls.append([-lits[i],-lits[j]])
for a in R:
    for b in R:
        exactly_one([xv(a,b,c) for c in R]); exactly_one([yv(a,b,c) for c in R])
    for c in R:
        exactly_one([xv(a,b,c) for b in R]); exactly_one([xv(b,a,c) for b in R])
        exactly_one([yv(a,b,c) for b in R]); exactly_one([yv(b,a,c) for b in R])
for a in R:
    for b in R:
        for c in R:
            for d in R:
                cls.append([-xv(a,b,c),-xv(b,c,d),yv(a,b,d)])
# dedupe
cls=list({tuple(sorted(c)) for c in cls})
print('vars',top[0],'clauses',len(cls),flush=True)
import random
random.seed(seed); random.shuffle(cls)
with Solver(name=solvername,bootstrap_with=cls) as s:
    r=s.solve()
    print('SAT' if r else 'UNSAT',flush=True)
    if r:
        mo=set(l for l in s.get_model() if l>0)
        L=[[next(c for c in R if xv(a,b,c) in mo) for b in R] for a in R]
        for row in L: print(' '.join(map(str,row)))
        # verify
        ok=all(sorted(row)==list(R) for row in L) and all(sorted(L[a][b] for a in R)==list(R) for b in R)
        M=[[L[b][L[a][b]] for b in R] for a in R]
        ok2=all(sorted(row)==list(R) for row in M) and all(sorted(M[a][b] for a in R)==list(R) for b in R)
        print('verified',ok,ok2)
