# 2606.30588 Conj 1.6: min-outdegree vertex v with no Seymour vertex within distance R=floor(delta/3)?
# Layers 0..R+2 from v; vertices in layers 0..R non-Seymour, layers 1..R+1 have outdegree>=delta; last layer free.
import sys
from ortools.sat.python import cp_model
def run(dl,R,sizes,T,exact_reg=False):
    L=[1,dl]+sizes; lay=[];
    for i,s in enumerate(L): lay+= [i]*s
    n=len(lay); m=cp_model.CpModel(); e={}
    for a in range(n):
        for b in range(n):
            if a!=b and lay[b]<=lay[a]+1 and lay[a]<=R+1: e[a,b]=m.NewBoolVar('')
    for a in range(n):
        for b in range(a):
            if (a,b) in e and (b,a) in e: m.Add(e[a,b]+e[b,a]<=1)
    for b in range(1,dl+1): m.Add(e[0,b]==1)
    for a in range(n):
        if 1<=lay[a]<=R+1: m.Add(sum(e[a,b] for b in range(n) if (a,b) in e)>=dl)
        if lay[a]>=2: m.AddBoolOr([e[b,a] for b in range(n) if lay[b]==lay[a]-1])
        if lay[a]<=R:
            S=[]
            for w in range(n):
                if w==a: continue
                mids=[b for b in range(n) if (a,b) in e and (b,w) in e and b!=w]
                if not mids: continue
                x=m.NewBoolVar(''); S.append(x)
                for b in mids:
                    c=[e[a,b].Not(),e[b,w].Not(),x]
                    if (a,w) in e: c.append(e[a,w])
                    m.AddBoolOr(c)
            m.Add(sum(S)+1<=sum(e[a,b] for b in range(n) if (a,b) in e))
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=T; s.parameters.num_workers=1 if T<20 else 3
    r=s.Solve(m); nm=s.StatusName(r)
    if r in(2,4): print(dl,sizes,nm,[(a,b) for (a,b) in e if s.Value(e[a,b])],flush=True)
    else: print(dl,sizes,nm,round(s.WallTime(),1),flush=True)
    return nm
if __name__=="__main__":
    dl=int(sys.argv[1]);R=dl//3;T=float(sys.argv[2])
    if R==1:
        for s in range(dl-1,0,-1):
            for t in range(0,int(sys.argv[3])+1): run(dl,R,[s,t],T)
    else:
        for t in range(1,int(sys.argv[3])+1):
            for u in range(0,t+3): run(dl,R,[dl-1,t,u],T)
