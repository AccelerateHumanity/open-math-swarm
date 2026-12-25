from gen import *
import json
out={}
for lay,n0,z,C1 in [('PFFFQFPFFF',28,(6,5,0),10),('BPBQQ',30,(2,1,3),10)]:
    C2=C1+n0//2; cfg=Cfg(lay,n0,z)
    Ts=[solve(cfg,0,C1,C2)]; Ts.append(solve(cfg,1,C1,C2)); common=set(Ts[0])&set(Ts[1]); Ts.append(solve(cfg,2,C1,C2,avoid=common))
    assert all(isinstance(T,list) for T in Ts),Ts
    dl=[[cfg.d(n0,r,c) for c in range(n0)] for r in range(n0)]
    K=min(K for K in range(2,n0-5,2) if all(dl[r][c]==dl[r][K-2+c%2] for r in range(n0) for c in range(K,n0)))
    for m in range(0,61):
        n=n0+4*m; L=cfg.sq(n)
        if m<12: assert latin(L)
        D=[[cfg.d(n,r,c) for c in range(n)] for r in range(n)]
        assert all(D[r][c]==dl[r][c if c<K else K-2+c%2] for r in range(n0) for c in range(n))
        mx=[max(x) for x in D]; assert sum(mx)==n//2+1 and sum(min(x) for x in D)>-n//2
        for (r,c) in cfg.sp: assert mx[r]==D[r][c] and D[r].count(mx[r])==1
        E=[extend(cfg,C1,C2,int(i==2),T,m) for i,T in enumerate(Ts)]
        assert all(istrans(cfg,n,x) for x in E); assert not set(E[0])&set(E[1])&set(E[2])
    print(lay,n0,'K',K,cfg.sp,[[c for r,c in sorted(T)] for T in Ts])
    out[n0]=dict(lay=lay,z=z,C1=C1,C2=C2,K=K,sp=cfg.sp,D=[dl[r][:K] for r in range(n0)],T=[[c for r,c in sorted(T)] for T in Ts])
json.dump(out,open('config.json','w'))
