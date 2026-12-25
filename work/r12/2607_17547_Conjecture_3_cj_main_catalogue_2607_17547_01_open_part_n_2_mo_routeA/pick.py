from gen import *
import json
out={}
for lay,n0,z,C1,x in [('PFFFQFPFFF',28,(6,5,0),10,0),('BPFFFBQQ',30,(4,3,1),12,4)]:
    C2=C1+n0//2; cfg=Cfg(lay,n0,z)
    Ts=joint(cfg,C1,C2,30,(x,)); assert len(Ts)==4
    dl=[[cfg.d(n0,r,c) for c in range(n0)] for r in range(n0)]
    K=min(K for K in range(2,n0-5,2) if all(dl[r][c]==dl[r][K-2+c%2] for r in range(n0) for c in range(K,n0)))
    for m in range(0,61):
        n=n0+4*m; L=cfg.sq(n)
        assert latin(L)
        D=[[cfg.d(n,r,c) for c in range(n)] for r in range(n)]
        assert all(D[r][c]==dl[r][c if c<K else K-2+c%2] for r in range(n0) for c in range(n))
        mx=[max(x) for x in D]; assert sum(mx)==n//2+1 and sum(min(x) for x in D)>-n//2
        for (r,c) in cfg.sp: assert mx[r]==D[r][c] and D[r].count(mx[r])==1
        E=[extend(cfg,C1,C2,int(i==3),T,m) for i,T in enumerate(Ts)]
        assert all(istrans(cfg,n,x) for x in E); assert not set(E[0])&set(E[1])&set(E[2])&set(E[3])
    out[n0]=dict(lay=lay,z=z,C1=C1,C2=C2,K=K,sp=cfg.sp,D=[dl[r][:K] for r in range(n0)],T=[[c for r,c in sorted(T)] for T in Ts])
    print(lay,n0,'K',K,cfg.sp,*out[n0]['T'],sep='\n'); 
    for r in range(n0):
        if any(dl[r][:K]): print(r,dl[r][:K])
json.dump(out,open('config.json','w'))
