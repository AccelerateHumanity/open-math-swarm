# group Z x Z/h (box |a|<=A) or, h=0, Z x Z box; hypotheses chosen by mode. No derived lemmas assumed.
# (a "doubling" lemma u in U => 2u notin S is FALSE: e=5, S={4,0,1,2}, u=2)
import sys
from pysat.solvers import Cadical153
def run(A,h,B,pos,negs,show=False):
    v={}
    bs=range(h) if h else range(-B,B+1)
    for a in range(-A,A+1):
        for b in bs: v[a,b]=len(v)+1
    red=(lambda p:(p[0],p[1]%h)) if h else (lambda p:p)
    s=Cadical153()
    for p in v:
        for q in v:
            P=red((p[0]+q[0],p[1]+q[1]));D=red((p[0]-q[0],p[1]-q[1]));E=red((-D[0],-D[1]))
            if P not in v or D not in v: continue
            s.add_clause([-v[p],-v[q],v[P],v[D]]); s.add_clause([-v[p],-v[q],v[P],v[E]])
    for p in pos: s.add_clause([v[red(p)]])
    for p in negs: s.add_clause([-v[red(p)]])
    r=s.solve()
    if r and show:
        M=set(x for x in s.get_model() if x>0)
        for a in range(A,-A-1,-1): print("%3d "%a+''.join('#' if v[a,b] in M else '.' for b in bs))
    return r
if __name__=="__main__":
    TUU=([(0,0),(1,0),(-1,0),(0,1),(0,-1),(1,1),(1,2)],[(-1,-1),(-1,-2)])
    UV=([(0,0),(1,0),(1,1)],[(-1,0),(-1,-1),(0,1)])   # u,v in U, v-u notin S
    for nm,H in (("TUU",TUU),("UV",UV)):
        print(nm,"free",run(5,0,12,*H,show=True))
        for h in range(3,14): print(nm,h,[run(A,h,0,*H) for A in (2,3,5,8)])
