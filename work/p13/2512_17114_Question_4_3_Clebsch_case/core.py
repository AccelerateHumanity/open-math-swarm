# shrink the set of certificate instances needed inside the sorted cone c0=max, c1>=c2>=c4>=c8>=c15
from hall import *
import json,random
reps=[ (tuple(tuple(p) for p in F),tuple(z),tuple((tuple(A),tuple(N)) for A,N in H)) for F,z,H in json.load(open('reps.json'))]
X=[z3.Real(f'c{i}') for i in V]
def norm(ct):
    F,z,H=ct; f=lambda t:tuple(sorted(t)); return (f(f(p) for p in F),f(z),f((f(A),f(N)) for A,N in H))
def Sset(ct): return sorted({x for A,_ in ct[2] for x in A})
def cond(ct):
    F,zu,H=ct
    ne=Sset(ct)
    r=[('z',u) for u in zu]+[('h',A,N) for A,N in H]
    r.append(('n',tuple(ne)) if ne else ('p',F[0]))
    return r
def zc(k):
    s=lambda T:z3.Sum([X[x] for x in T])
    if k[0]=='z': return X[k[1]]<=0
    if k[0]=='h': return s(k[1])<=s(k[2])
    if k[0]=='n': return s(k[1])>0
    if k[0]=='p': return z3.And(X[k[1][0]]>0,X[k[1][1]]>0)
base=[x>=0 for x in X]+[X[0]>=x for x in X[1:]]+[X[x]>=X[y] for x,y in zip(E,E[1:])]+[X[0]>0]
stars=[('star',v,[x for x in V if x!=v and not adj(x,v)]) for v in V]
cyc=[('cyc',(x,y)+d,[z for z in V if z not in (x,y)+d]) for (x,y),d in dual.items() if x<y and x<min(d)]
def items(reps):
    I=[]
    for i,ct in enumerate(reps):
        for k in sorted({image(g,norm(ct)) for g in auts}): I.append((i,k))
    return I
if __name__=='__main__':
    I=items(reps); print(len(I))
    S=z3.SolverFor('QF_LRA'); S.add(base)
    # lazily grow, then minimise core
    lab={}
    for j,t in enumerate(stars+cyc):
        b=z3.Bool(f't{j}'); lab[f't{j}']=t; S.add(z3.Implies(b,z3.Or([X[x]>0 for x in t[2]])))
    clauses={}
    for j,(i,ct) in enumerate(I):
        clauses[f'k{j}']=z3.Or([z3.Not(zc(k)) for k in cond(ct)]); 
    act=[z3.Bool(n) for n in lab]
    added=set()
    def solve(active):
        """lazy: restrict to active names; returns core or None"""
        while True:
            r=S.check([z3.Bool(n) for n in active if n[0]=='t' or n in added])
            if r==z3.unsat: return [str(x) for x in S.unsat_core()]
            M=S.model(); c=[M.eval(x,model_completion=True).as_fraction() for x in X]
            hit=[n for n in active if n[0]=='k' and n not in added and all_(I[int(n[1:])][1],c)]
            if not hit: return None
            for n in random.sample(hit,min(20,len(hit))): S.add(z3.Implies(z3.Bool(n),clauses[n])); added.add(n)
    def all_(ct,c):
        for k in cond(ct):
            if k[0]=='z' and c[k[1]]>0: return False
            if k[0]=='h' and sum(c[x] for x in k[1])>sum(c[x] for x in k[2]): return False
            if k[0]=='n' and sum(c[x] for x in k[1])==0: return False
            if k[0]=='p' and min(c[k[1][0]],c[k[1][1]])==0: return False
        return True
    random.seed(int(sys.argv[1]))
    core=solve(list(lab)+list(clauses)); print('first core',core and len(core))
    chg=True
    while chg:
        chg=False
        for n in random.sample(core,len(core)):
            if n not in core: continue
            r=solve([m for m in core if m!=n])
            if r is not None: core=r; chg=True
    print('min core',len(core),Counter(I[int(n[1:])][0]+1 if n[0]=='k' else lab[n][0] for n in core))
    out=[]
    for n in core:
        out.append(('t',lab[n]) if n[0]=='t' else ('k',I[int(n[1:])]))
    json.dump(out,open(f'core{sys.argv[1]}.json','w'))
