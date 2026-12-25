from gen import *
def scanj(lay,n0,maxc=40,shifts=(0,)):
    gk=[ch for ch in lay if ch in'PQ']
    C1=n0//2-2 if (n0//2)%2==0 else n0//2-3   # one large even cut suffices up to shift of all z
    C2=C1+n0//2; Z=[]
    base=Cfg(lay,n0,[int(k=='Q') for k in gk])
    for r in range(n0):
        if base.row[r][0] in'BF' and len(rowdom(base,r,C1,C2,0))<2: return []
    for g in range(3):
        ok=[]
        for z in range(gk[g]=='Q',C1+6,2):
            zz=[int(k=='Q') for k in gk]; zz[g]=z; cfg=Cfg(lay,n0,zz); r0=cfg.sp[g][0]-(2 if gk[g]=='P' else 1); s0=cfg.sp[g][0]
            if all(len(rowdom(cfg,r,C1,C2,0))>=(1 if r==s0 else 2) for r in range(r0,r0+SZ[gk[g]])) and rowdom(cfg,s0,C1,C2,1) and latin(cfg.sq(n0)) and latin(cfg.sq(n0+4)): ok.append(z)
        if not ok: return []
        Z.append(ok)
    co=list(itertools.product(*Z)); random.shuffle(co); res=[]
    for z in co[:maxc]:
        cfg=Cfg(lay,n0,z)
        if all(isinstance(solve(cfg,i,C1,C2,tl=3),list) for i in range(3)):
            if isinstance(joint(cfg,C1,C2,10),list): res.append((z,C1)); 
            else: print('   nojoint',lay,z)
    return res
if __name__=="__main__":
    n0=int(sys.argv[1]); lim=float(sys.argv[2]); random.seed(int(sys.argv[3])); t0=time.time()
    L={28:'PPQ',30:'PQQBB',32:'PPQB',34:'PQQBBB',36:'PPQBB',38:'PQQBBBB',40:'PPQBBB',42:'PQQBBBBB'}[n0]
    free=n0-sum(SZ[c] for c in L); k=0
    while time.time()-t0<lim:
        x=list(L)+['F']*random.randrange(0,free+1); random.shuffle(x); lay=''.join(x)
        if lay[0]=='F': continue
        k+=1; f=scanj(lay,n0)
        if f: print('FULL',lay,n0,len(f),f[:6],round(time.time()-t0),flush=True)
    print(n0,'layouts',k)
