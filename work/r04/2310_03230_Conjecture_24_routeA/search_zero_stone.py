# smallest signed tiling of a stone by bones and snakes only; and of a bone by stones only
from ortools.sat.python import cp_model
def rot(c): x,y=c; return (-y,x+y)      # rotation by 60 degrees, axial coordinates
def orient(t,refl=False):
    S=set(); ts=[t]+([[(y,x) for x,y in t]] if refl else [])
    for u in ts:
        for _ in range(6):
            u=[rot(c) for c in u]; m=min(u); S.add(tuple(sorted((x-m[0],y-m[1]) for x,y in u)))
    return sorted(S)
stone=orient([(0,0),(1,0),(0,1)]); bone=orient([(0,0),(1,0),(2,0)]); snake=orient([(0,0),(1,0),(1,1),(2,1)],True)
print(len(stone),len(bone),len(snake),snake)
def solve(target,kinds,R=3):
    m=cp_model.CpModel(); cells={(x,y):[] for x in range(-R,R+2) for y in range(-R,R+2)}; V=[]
    for n,t in [(n,t) for n in kinds for t in {'stone':stone,'bone':bone,'snake':snake}[n]]:
        for (a,b) in cells:
            T=tuple((a+x,b+y) for x,y in t)
            if all(c in cells for c in T):
                p,q=m.NewBoolVar(''),m.NewBoolVar(''); m.Add(p+q<=1); V.append((n,T,p,q))
                for c in T: cells[c].append(p-q)
    for c,l in cells.items(): m.Add(sum(l)==(c in target))
    m.Minimize(sum(p+q for _,_,p,q in V))
    s=cp_model.CpSolver(); s.parameters.num_workers=2; s.parameters.max_time_in_seconds=120; r=s.Solve(m); print(target,kinds,s.StatusName(r),s.ObjectiveValue())
    for n,T,p,q in V:
        if s.Value(p)or s.Value(q): print(' ', '+' if s.Value(p) else '-',n,T)
solve([(0,0),(1,0),(0,1)],['bone','snake']); solve([(0,0),(1,0),(2,0)],['stone'])
