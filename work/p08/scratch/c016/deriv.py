from drinfeld import *
from minor import detp
import sys
def colbasis(T,p):
    # return list of column indices forming basis of column space
    n=len(T); M=[[T[a][b] for a in range(n)] for b in range(n)]  # rows = columns of T
    basis=[]; red=[]
    for b in range(n):
        v=M[b][:]
        for (piv,u) in red:
            if v[piv]: f=v[piv]; v=[(x-f*y)%p for x,y in zip(v,u)]
        piv=next((i for i in range(n) if v[i]),None)
        if piv is None: continue
        iv=pow(v[piv],p-2,p); v=[x*iv%p for x in v]
        red=[(pv,[(x-u[piv]*y)%p for x,y in zip(u,v)]) for (pv,u) in red]+[(piv,v)]
        basis.append(b)
    return basis
def test(q,p,j,n):
    T=Tmat(q,p,j,n); B=colbasis(T,p); r=len(B)
    if r==0: return None
    c=(n+1)//2
    # Y H X with X = T[:,B]; need Y with T = X Y: since T idempotent, choose Y = rows... use B on Im T: B-matrix of T H restricted to Im T
    # compute det of matrix C (r x r) solving X C = T H X ; use pivot rows
    X=[[T[a][b] for b in B] for a in range(n)]
    THX=[[sum(T[a][k]*(k+1-c)*X[k][s] for k in range(n))%p for s in range(r)] for a in range(n)]
    # pick r independent rows of X
    rows=[]; 
    for a in range(n):
        cand=rows+[a]
        sub=[X[i] for i in cand]
        # rank check
        if rank_p([row+[0]*(n-r) for row in sub]+[[0]*n]*(n-len(sub)) if False else None or 0,p) if False else True: pass
    # simpler: use rank via transpose
    from itertools import combinations
    rk=0; rows=[]
    for a in range(n):
        trial=rows+[a]
        M=[X[i]+[0]*(len(trial)-r) if len(trial)>r else X[i] for i in trial]
        # rank of trial x r matrix
        mm=[[X[i][s] for s in range(r)] for i in trial]
        # gaussian
        mm2=[row[:] for row in mm]; k=0
        for col in range(r):
            pv=next((t for t in range(k,len(mm2)) if mm2[t][col]),None)
            if pv is None: continue
            mm2[k],mm2[pv]=mm2[pv],mm2[k]; iv=pow(mm2[k][col],p-2,p)
            for t in range(len(mm2)):
                if t!=k and mm2[t][col]:
                    f=mm2[t][col]*iv%p; mm2[t]=[(x-f*y)%p for x,y in zip(mm2[t],mm2[k])]
            k+=1
        if k==len(trial): rows=trial
        if len(rows)==r: break
    Xs=[X[i] for i in rows]; Ts=[THX[i] for i in rows]
    # C = Xs^{-1} Ts ; det C = det Ts / det Xs
    return detp(Ts,p), r
if __name__=="__main__":
    for (p,rr) in [(3,1),(5,1),(7,1),(3,2),(11,1),(13,1),(5,2),(3,3)]:
        q=p**rr; fails=[]; cnt=0
        for j in range(q-1):
            for n in range(1,int(sys.argv[1]),2):
                res=test(q,p,j,n)
                if res is None: continue
                cnt+=1
                if res[0]==0: fails.append((j,n,res[1]))
        print(q,cnt,len(fails),fails[:15],flush=True)
