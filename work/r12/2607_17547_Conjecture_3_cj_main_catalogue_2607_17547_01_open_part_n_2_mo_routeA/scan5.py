# systematic: per (C1,C2), gadget positions z feasible separately, then CP-SAT on combinations
from fam import *
n0=int(sys.argv[1]); seed=int(sys.argv[2]); lim=float(sys.argv[3]); random.seed(seed)
t0=time.time()
par=(0,0,1) if n0%4==0 else (0,1,1)
off={0:[(0,4),(4,8),(8,11)],2:[(0,4),(4,7),(7,10)]}[n0%4]
def rowok(cfg,r,C1,C2,want):
    n=cfg[0]
    for c in range(n):
        if delta(cfg,n,r,c)!=want: continue
        s=(r+c+want)%n
        if (C1<=c<C2)!=(C1<=s<C2) and all(delta(cfg,n+4*m,r,cmap(C1,C2,m,c))==want for m in(1,2,3)): return True
    return False
cuts=[(a,a+n0//2) for a in range(n0//2+1)]
random.shuffle(cuts); st=[0,0,0]; found=0
for C1,C2 in cuts:
    if time.time()-t0>lim: break
    Z=[]
    for g in range(3):
        ok=[]
        for z in range(par[g],n0,2):
            zz=list(par); zz[g]=z; cfg=(n0,tuple(zz))
            good=True
            for r in range(*off[g]):
                M=max(delta(cfg,n0,r,c) for c in range(n0))
                if not rowok(cfg,r,C1,C2,M) : good=False;break
                if r==specials(cfg)[g][0] and not rowok(cfg,r,C1,C2,M-1): good=False;break
            if good and latin(square(cfg,n0+4)) and latin(square(cfg,n0)): ok.append(z)
        Z.append(ok)
    combos=[(a,b,c) for a in Z[0] for b in Z[1] for c in Z[2]]
    random.shuffle(combos)
    best=0
    for z in combos[:12]:
        cfg=(n0,z); r=0
        for i in range(3):
            T=solve(cfg,i,C1,C2,tl=3)
            st[0]+=1
            if not isinstance(T,list): st[1]+=T=='TO'; break
            r+=1
        best=max(best,r)
        if r: print(r,z,C1,C2,flush=True)
    st[2]+=len(combos)
    print('cut',C1,C2,[len(x) for x in Z],best,st,round(time.time()-t0),flush=True)
