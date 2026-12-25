# H_k: s=4 with the whole s=2 term: 2*loss_4 <= 2*N_2+N_6 (k=19..90), plus U_k with full neighbours: loss_s <= N_{s-2}+N_{s+2}, s=0 mod 6
import numpy as np
exec(open('/home/user/open-math-swarm/work/p03/scratch/c065/uh.py').read().split("badU=[]")[0])
b4=[];bu=[]
for k in range(8,71):
    L=k*(k+2)+10; g={s:gb(k,s) for s in range(0,k+1,2)}
    Q=np.zeros(L,dtype=object); add(Q,g[2],4,1);add(Q,g[2],4,1);add(Q,g[6],24,1)
    for _ in range(2): add(Q,g[4],11,-1);add(Q,g[4],12,1)
    if min(Q)<0:b4.append((k,[(i,int(x)) for i,x in enumerate(Q) if x<0][:4]))
    for s in range(6,k+1,6):
        Q=np.zeros(L,dtype=object); add(Q,g[s-2],(s-2)*s//2,1)
        if s+2<=k: add(Q,g[s+2],(s+2)*(s+4)//2,1)
        add(Q,g[s],s*(s+1)//2+s//3,-1);add(Q,g[s],s*(s+2)//2,1)
        if min(Q)<0: bu.append((k,s,[(i,int(x)) for i,x in enumerate(Q) if x<0][:4]))
print("s=4 fails",b4);print("U full-weight fails",bu)
