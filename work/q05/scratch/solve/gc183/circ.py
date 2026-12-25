# x_i cycle len l; u_k ~ x_k,x_{k+1},x_{k+p},x_{k+p+1}; u_k !~ u_{k+1}. Lazily forbid claws; and induced trees/even cycles of order >= l
import sys, itertools
from pysat.solvers import Cadical153, Glucose4
def run(l,p,window=None):
    n=2*l; E={}
    for i in range(l):
        for j in range(i+1,l): E[i,j]= (j-i in(1,l-1))
    for k in range(l):
        s={k,(k+1)%l,(k+p)%l,(k+p+1)%l}
        for i in range(l): E[i,l+k]= i in s
        for m in range(k+1,l): E[l+k,l+m]= False if m-k in(1,l-1) else None
    var={};c=0
    for e,v in E.items():
        if v is None: c+=1; var[e]=c
    g=lambda a,b:(min(a,b),max(a,b))
    S=Glucose4()
    def clause(neg): # neg list of (pair, value): forbid conjunction
        cl=[]
        for e,val in neg:
            if E[e] is None: cl.append(-var[e] if val else var[e])
            elif E[e]!=val: return None
        return cl
    for a in range(n):
        for t in itertools.combinations([b for b in range(n) if b!=a],3):
            cl=clause([(g(a,b),True) for b in t]+[(g(b,d),False) for b,d in itertools.combinations(t,2)])
            if cl is not None: S.add_clause(cl)
    it=0
    print(l,p,"claw only sat?",S.solve(),flush=True)
    used=[]
    while S.solve():
        it+=1
        mod=set(x for x in S.get_model() if x>0)
        A=[[False]*n for _ in range(n)]
        for (a,b),v in E.items():
            A[a][b]=A[b][a]= v if v is not None else var[a,b] in mod
        # find induced path of order l
        nb=[[y for y in range(n) if A[x][y]] for x in range(n)]
        res=None
        sys.setrecursionlimit(10000)
        def ext(path,bad):
            if len(path)==l: return path
            for y in nb[path[-1]]:
                if y in bad: continue
                r=ext(path+[y],bad|set(nb[path[-1]])|{y})
                if r: return r
            return None
        for s in range(n):
            res=ext([s],{s})
            if res: break
        if not res:
            print("SURVIVOR",l,p,[ (e[0]-l,e[1]-l) for e in var if var[e] in mod]);return
        used.append(res)
        # all rotations
        for r in range(l):
            pr=[(x+r)%l if x<l else l+(x-l+r)%l for x in res]
            cl=clause([(g(pr[i],pr[j]),j==i+1) for i in range(l) for j in range(i+1,l)])
            if cl is not None: S.add_clause(cl)
    print("UNSAT",l,p,"iters",it)
    for r in used[:12]: print([('x%d'%x if x<l else 'u%d'%(x-l)) for x in r])
run(int(sys.argv[1]),int(sys.argv[2]))
