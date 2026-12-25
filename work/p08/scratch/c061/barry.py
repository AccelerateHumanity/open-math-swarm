import sys,bisect
R=int(sys.argv[1]); 
import numpy as np
B=int(1.5*R*R*2.2)+20000
S=bytearray(2*B*B//B*40+0) if 0 else None
# set based: store covered positions in bytearray up to LIM; T_m tail handled as formula check
LIM=int(sys.argv[2]); S=bytearray(LIM)
mx=0;res=[]
for r in range(1,R+1):
    a=S.find(0,1); used={a}; s=a; sums=[a]; lo=1; top=a; blocks=0; clean=None; first=None; maxjump=0; usedbig=0
    while True:
        while lo in used: used.discard(lo); lo+=1
        x=lo
        while True:
            if x not in used:
                if s+x>=LIM: x=0;break
                if not S[s+x]: break
                blocks+=1
            x+=1
        if x==0: break
        if x>lo: usedbig=max(usedbig,x-lo)
        used.add(x); s+=x; sums.append(s); top=max(top,x)
        if x==a-1 and r>1: print("row",r,"a",a,"USES a-1 at step",len(sums))
        if clean is None:
            while lo in used: used.discard(lo); lo+=1
            if lo==a-1 and len(used)==top-lo: clean=(top,len(sums),blocks,usedbig)
    for t in sums:S[t]=1
    res.append((r,a,lo,clean))
    if r<=12 or r%50==0 or (r>3 and lo!=a-1): print(r,"a",a,"smallest omitted",lo,"clean(top,steps,blocks,maxskip)",clean,"top-a",(clean[0]-a) if clean else None,flush=True)
print("max top-a",max((c[3][0]-c[1],c[0]) for c in res if c[3]), "unclean rows",[c[0] for c in res if not c[3]][:10])
