# search for 4-uniform linear crown-free hypergraphs with > 4n/3 edges, max degree 7, invariant under Z_m acting on t copies of Z_m (+ f fixed points)
import itertools,sys,time
from pysat.solvers import Cadical153
from pysat.card import CardEnc,EncType
from math import gcd
class PBEnc:  # small integer weights by repeating literals
    @staticmethod
    def atmost(lits,ws,k,top_id):
        return CardEnc.atmost([l for l,w in zip(lits,ws) for _ in range(w)],bound=k,top_id=top_id,encoding=EncType.seqcounter)
    @staticmethod
    def atleast(lits,ws,k,top_id):  # at least k = at most (n-k) false; use a forward counter with top outputs
        g=0
        for w in ws: g=gcd(g,w)
        L=[l for l,w in zip(lits,ws) for _ in range(w//g)];k=-(-k//g)
        class R: pass
        R=R();R.clauses=[];t=top_id;prev=None
        # s[j] true => at least j+1 true among first i
        for l in L:
            cur=[t+j+1 for j in range(k)];t+=k
            for j in range(k):
                a=[-cur[j]]+([prev[j]] if prev else [])
                R.clauses.append(a+[l])
                if j: R.clauses.append(a+([prev[j-1]] if prev else []))
            prev=cur
        R.clauses.append([prev[k-1]]);R.nv=t
        return R
from pysat.formula import IDPool
def run(r,m,t,f,tl):
    n=m*t+f
    sh=lambda x,g:(x//m)*m+(x%m+g)%m if x<m*t else x
    orbs=[];seen=set()
    for B in itertools.combinations(range(n),r):
        if B in seen: continue
        o={tuple(sorted(sh(x,g) for x in B)) for g in range(m)};seen|=o
        o=list(o)
        if all(len(set(a)&set(b))<=1 for a in o[:1] for b in o[1:]): orbs.append([frozenset(e) for e in o])
    cov={};deg={}
    for i,o in enumerate(orbs,1):
        for e in o:
            for p in itertools.combinations(sorted(e),2): cov.setdefault(p,set()).add(i)
    reps=[c*m for c in range(t)]+list(range(m*t,n))
    cl=set()
    for p in cov:
        for a,b in itertools.combinations(sorted(cov[p]),2): cl.add((-a,-b))
    S=Cadical153(bootstrap_with=[list(c) for c in cl]);top=len(orbs)
    for v in reps:
        L=[(i,sum(v in e for e in o)) for i,o in enumerate(orbs,1)];L=[x for x in L if x[1]]
        if not L: return print(m,t,f,'no blocks')
        enc=PBEnc.atmost([a for a,_ in L],[w for _,w in L],2*r-1,top_id=top);top=max(top,enc.nv)
        for c in enc.clauses:S.add_clause(c)
    need=r*n//(r-1)+1
    enc=PBEnc.atleast(list(range(1,len(orbs)+1)),[len(o) for o in orbs],need,top_id=top)
    for c in enc.clauses:S.add_clause(c)
    T=time.time();it=0
    while time.time()-T<tl:
        it+=1
        if not S.solve(): return print(r,n,(m,t,f),'orbits',len(orbs),'need',need,'UNSAT',it,round(time.time()-T,1),flush=True)
        M=S.get_model();E={}
        for i,o in enumerate(orbs,1):
            if M[i-1]>0:
                for e in o:E[e]=i
        adj={v:[e for e in E if v in e] for v in range(n)};C=set()
        for i,o in enumerate(orbs,1):
            if M[i-1]>0:
                e=o[0];L=[[g for g in adj[v] if g!=e] for v in e]
                for a,b,c in itertools.combinations(L,3):
                    for x in a:
                        for y in b:
                            if x&y: continue
                            for z in c:
                                if not x&z and not y&z: C.add(frozenset((i,E[x],E[y],E[z])))
        if not C: print('COUNTEREXAMPLE',r,n,(m,t,f),[sorted(e) for e in E],flush=True);return
        for c in sorted(C,key=len)[:3000]:S.add_clause([-x for x in c])
    print(r,n,(m,t,f),'orbits',len(orbs),'need',need,'timeout',it,flush=True)
r=int(sys.argv[1])
J=sorted((m*t+f,m,t,f) for m in range(int(sys.argv[2]),20) for t in range(1,6) for f in(0,1) if int(sys.argv[3])<=m*t+f<=int(sys.argv[4]))
for n,m,t,f in J: run(r,m,t,f,float(sys.argv[5]))
