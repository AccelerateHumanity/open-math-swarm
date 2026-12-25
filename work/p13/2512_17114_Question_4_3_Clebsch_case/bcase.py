from core import *
E5=E
S5=[0]
for e in E5[:4]: S5.append(S5[-1]^e)
T5=[S5[(i-1)%5]^S5[(i+1)%5]^S5[i] for i in range(5)]
R=[x for x in V if x not in S5+T5]
C5s={tuple(sorted(g[s] for s in S5)) for g in auts}; assert len(C5s)==192
name={**{x:f's{i}' for i,x in enumerate(S5)},**{x:f't{i}' for i,x in enumerate(T5)},**{x:f'r{i}' for i,x in enumerate(R)}}
if __name__=='__main__':
    print('S',S5,'T',T5,'R',R)
    print('adj R',[(name[r],[name[y] for y in V if adj(r,y)]) for r in R]); print('adj T',[(name[r],[name[y] for y in V if adj(r,y)]) for r in T5])
    I=items(reps)
    random.seed(1)
    for B in [(),(0,),(0,1),(0,2),(0,1,2),(0,1,3),(0,1,2,3),(0,1,2,3,4)]:
        S=z3.SolverFor('QF_LRA')
        for x in X: S.add(x>=0)
        for i in range(5):
            S.add(X[S5[i]]>0); S.add(X[T5[i]]<=0 if i in B else X[S5[i]]<=X[T5[i]])
        lab={}
        for j,C in enumerate(sorted(C5s)):
            if C!=tuple(sorted(S5)):
                lab[f'm{j}']=C; S.add(z3.Implies(z3.Bool(f'm{j}'),z3.Or([X[x]<=0 for x in C]+[z3.Sum([X[x] for x in S5])<=z3.Sum([X[x] for x in C])])))
        # keep only instances whose zero set is compatible
        J={f'k{j}':t for j,t in enumerate(I) if not set(t[1][1])&(set(S5)|{T5[i] for i in range(5) if i not in B})}
        added=set()
        def ok(ct,c):
            for k in cond(ct):
                if k[0]=='z' and c[k[1]]>0: return False
                if k[0]=='h' and sum(c[x] for x in k[1])>sum(c[x] for x in k[2]): return False
                if k[0]=='n' and sum(c[x] for x in k[1])==0: return False
                if k[0]=='p' and min(c[k[1][0]],c[k[1][1]])==0: return False
            return True
        def solve(active):
            while True:
                r=S.check([z3.Bool(n) for n in active if n[0]=='m' or n in added])
                if r==z3.unsat: return [str(x) for x in S.unsat_core()]
                M=S.model(); c=[M.eval(x,model_completion=True).as_fraction() for x in X]
                hit=[n for n in active if n[0]=='k' and n not in added and ok(J[n][1],c)]
                if not hit: return None
                for n in random.sample(hit,min(20,len(hit))): S.add(z3.Implies(z3.Bool(n),z3.Or([z3.Not(zc(k)) for k in cond(J[n][1])]))); added.add(n)
        def shrink(core):
            chg=True
            while chg:
                chg=False
                for n in random.sample(core,len(core)):
                    if n not in core: continue
                    r=solve([m for m in core if m!=n])
                    if r is not None: core=r; chg=True
            return core
        best=None
        for tr in range(6):
            r=solve(list(J)); w='nomin'
            if r is None: r=solve(list(lab)+list(J)); w='min'
            added=set(added)
            r=shrink(r)
            if best is None or len(r)<len(best): best=r
        print('B',B,w,len(best),Counter(J[n][0]+1 if n[0]=='k' else 'm' for n in best),flush=True)
        for n in best:
            if n[0]=='m': print('   min vs',[name[x] for x in lab[n]])
            else:
                f=lambda t:'+'.join(name[x] for x in t)
                F,z,H=J[n][1]; print('   ',J[n][0]+1,'pairs',' '.join(f(p) for p in F),'| zero',f(z),'|',', '.join(f(A)+'<='+f(N) for A,N in H))
