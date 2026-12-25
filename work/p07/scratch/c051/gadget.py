# local gadget near one cone point (angle 120): walls at offsets p (direction 0) and q (direction alpha); free inside radius r
from ortools.sat.python import cp_model
from fold import rot
import sys
corners=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def nm(p): return p[0]**2+p[0]*p[1]+p[1]**2
def canon(p): return min(rot(p,2*k) for k in range(3))
def sec(f,p,q):
    # f=3*centroid. coordinates (x,y)=x+y al. black iff in sector between ray y=p (dir 0) and ray x=q (dir alpha), some lift
    out=set()
    for k in range(3):
        x,y=rot(f,2*k)
        if x>0 or y>0:
            pass
        # lift with argument in (-30,90): use x+y>0 and -> region choose angle by coordinates
        if x>-y/2 and True:
            pass
        out.add((x,y))
    # choose lift with arg in [-30,90): direction -30: (2,-1); direction 90: (-1,2)
    for x,y in out:
        # between rays: coordinates in basis (2,-1),(-1,2): x=2s-t,y=-s+2t => s=(2x+y)/3,t=(x+2y)/3
        s=2*x+y;t=x+2*y
        if s>0 and t>=0 or (s>0 and t>=0): 
            return y>3*p and x>3*q
    raise Exception(f)
def run(p,q,r,R):
    F={};V=[]
    for x in range(-2*R,2*R+1):
        for y in range(-2*R,2*R+1):
            if nm((x,y))<=R*R:
                fs=[canon((3*x+corners[i][0]+corners[(i+1)%6][0],3*y+corners[i][1]+corners[(i+1)%6][1])) for i in range(6)]
                V.append(fs)
                for f in fs:F.setdefault(f,None)
    m=cp_model.CpModel();X={f:m.NewBoolVar('') for f in F}
    for f in F:
        if nm(f)>9*r*r: m.Add(X[f]==int(sec(f,p,q)))
    for fs in V:
        S=set(fs)
        if len(S)==2:m.Add(sum(X[f] for f in S)==1)
        else:
            z=m.NewIntVar(0,2,'');m.Add(sum(X[f] for f in fs)==3*z)
    s=cp_model.CpSolver();s.parameters.max_time_in_seconds=20;s.parameters.num_workers=2
    return s.StatusName(s.Solve(m))
for r in (3,5,7,9):
    print(r,{(p,q):run(p,q,r,r+3)[:5] for p in range(-2,3) for q in range(-2,3) if p<=q},flush=True)
