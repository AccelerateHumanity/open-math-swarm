from fam import *
n0=int(sys.argv[1]); random.seed(int(sys.argv[2])); t0=time.time(); lim=float(sys.argv[3])
st=[0,0,0]; seen=set()
while time.time()-t0<lim:
    z=(2*random.randrange(0,n0//2),2*random.randrange(0,n0//2)+(n0%4==2),2*random.randrange(0,n0//2)+1)
    C1=2*random.randrange(0,n0//2); C2=2*random.randrange(C1//2,n0//2)
    if (z,C1,C2) in seen: continue
    seen.add((z,C1,C2)); cfg=(n0,z)
    if n0%4==2 and max(z[0]+9,0)>=n0: continue
    if not latin(square(cfg,n0)) or not latin(square(cfg,n0+4)): continue
    r=[]
    for i in range(3):
        T=solve(cfg,i,C1,C2)
        if T is None: break
        st[0]+=1
        if not isinstance(T,list):
            st[1]+=T=='TO'; break
        r.append(T)
    if r: print(len(r),z,C1,C2,flush=True); st[2]+=1
print(st,len(seen))
