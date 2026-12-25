import sys
from fam import *
def toy(n,rows,C1,C2):
    M=cp_model.CpModel(); cs=[[] for _ in range(n)]; ss=[[] for _ in range(n)]; X={}
    for r,(d,p) in enumerate(rows):
        l=[]
        for c in range(n):
            if p is not None and c%2!=p: continue
            s=(r+c+d)%n
            if (C1<=c<C2)==(C1<=s<C2): continue
            v=M.NewBoolVar('');X[r,c]=v;l.append(v);cs[c].append(v);ss[s].append(v)
        if not l: return None
        M.AddExactlyOne(l)
    if any(not x for x in cs+ss): return None
    for x in cs+ss:M.AddExactlyOne(x)
    S=cp_model.CpSolver();S.parameters.max_time_in_seconds=3;S.parameters.num_workers=1
    st=S.Solve(M); return st in(cp_model.OPTIMAL,cp_model.FEASIBLE) and [k for k in X if S.Value(X[k])]
def scan(name,n,rows):
    assert len(rows)==n
    g=[(a,b) for a in range(0,n//2+1) for b in [a+n//2] if toy(n,rows,a,b)]
    print(name,n,sum(d for d,_ in rows)-n//2,len(g),g[:8],flush=True)
A=(2,1);B=(0,0);F=(0,None)
scan('hom',28,[A,F,B,F]*7)
scan('dense then free',28,[A,A,B,B]*6+[A,F,B,F])
P=[(3,None),(2,None),(1,None),(0,None)];Q=[(2,1),(1,None),(0,0)]
scan('gad noparity',28,P+P+[(2,None),(0,None),(0,None)]+[F]*17)
scan('blocks6 free',28,[(2,None)]*7+[F]*21)
scan('hom nopar',28,[(2,None),F,F,F]*7)
scan('half nopar',28,[(2,None),F]*7+[F]*14)
scan('1s',28,[(1,None)]*14+[F]*14)
scan('PF',28,[(3,None),(2,None),(1,None)]+[F]*7+[(3,None),(2,None),(1,None)]+[F]*7+[(2,None)]+[F]*7)
