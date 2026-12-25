import sys,random,time
from sq2 import *
import sq2
from ortools.sat.python import cp_model
SPEC={0:[(2,3),(6,7),(9,13)],2:[(2,3),(5,5),(8,7)]}
def ins(n,R,C1,C2,var,ents,m):
    """extend entries (r,c) of order n to order n+4m; var 0: A,B in C1 ; 1: A,B in C2"""
    out=[]
    for r,c in ents:
        out.append((r+4*m*(r>=R), c+2*m*(c>=C1)+2*m*(c>=C2)))
    D2=C2+2*m
    ab,ff=(C1,D2) if var==0 else (D2,C1)
    odd=lambda x:x if x%2 else x+1
    even=lambda x:x+1 if x%2 else x
    for i in range(m):
        t=2*(m-1-i)
        out+=[(R+4*i,odd(ab)+t),(R+4*i+1,odd(ff)+t),(R+4*i+2,even(ab)+t),(R+4*i+3,even(ff)+t)]
    return out
def istrans(n,E):
    return all(len(set(x))==n for x in ([e[0] for e in E],[e[1] for e in E],[(r+c+delta(n,r,c))%n for r,c in E]))
def cands(n,miss,avoid):
    sp=SPEC[n%4]; P={}
    for r in range(n):
        ds=[delta(n,r,c) for c in range(n)]; M=max(ds)
        want=M-1 if r==sp[miss][0] else M
        P[r]=[c for c in range(n) if ds[c]==want and (r,c) not in avoid]
    return P
def solve(n,miss,avoid=(),cut=None,tl=20,seed=1):
    P=cands(n,miss,avoid)
    if cut:
        R,C1,C2,var=cut
        ab,ff=(C1,C2) if var==0 else (C2,C1)
        if ff%2: return None
        # symbol cuts
        a=(R+ab)%n; f=(R+ff)%n; S1,S2=min(a,f),max(a,f)
        if S1==S2: return None
        # check block itself
        for m in(1,2):
            E=ins(n,R,C1,C2,var,[],m); N=n+4*m
            s=sorted((r+c+delta(N,r,c))%N for r,c in E)
            if s!=sorted(list(range(S1,S1+2*m))+list(range(S2+2*m,S2+4*m))): return None
        for r in P:
            q=[]
            for c in P[r]:
                s=(r+c+delta(n,r,c))%n; ok=True
                for m in(1,2,3):
                    N=n+4*m; (r2,c2),=ins(n,R,C1,C2,var,[(r,c)],m)[:1]
                    if (r2+c2+delta(N,r2,c2))%N!=s+2*m*(s>=S1)+2*m*(s>=S2) or delta(N,r2,c2)!=delta(n,r,c): ok=False;break
                if ok:q.append(c)
            P[r]=q
            if not q:return None
    M=cp_model.CpModel(); cs=[[] for _ in range(n)]; ss=[[] for _ in range(n)]; X={}
    for r in P:
        l=[]
        for c in P[r]:
            v=M.NewBoolVar(''); X[r,c]=v; l.append(v); cs[c].append(v); ss[(r+c+delta(n,r,c))%n].append(v)
        M.AddExactlyOne(l)
    if any(not x for x in cs+ss): return None
    for x in cs+ss: M.AddExactlyOne(x)
    S=cp_model.CpSolver(); S.parameters.max_time_in_seconds=tl; S.parameters.num_workers=1; S.parameters.random_seed=seed
    st=S.Solve(M)
    if st in(cp_model.OPTIMAL,cp_model.FEASIBLE): return [k for k in X if S.Value(X[k])]
    return False if st==cp_model.INFEASIBLE else 'TO'
if __name__=="__main__":
    for n in (28,30,32,34):
        for i in range(3):
            t=time.time(); T=solve(n,i,tl=60); print(n,i,T if not isinstance(T,list) else (istrans(n,T),T),round(time.time()-t,1),flush=True)
