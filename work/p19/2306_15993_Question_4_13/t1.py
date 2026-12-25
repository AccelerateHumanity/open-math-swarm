from lib import *
import sys
for n in (3,4,5,6):
    C=chain(tuple(range(n))); print(n,len(C),len(set(C)),is_maximal(set(C),n))
random.seed(5); best=None
for k in range(400):
    D=random_pp(6); m=missing(D,6)
    if not m: continue
    assert is_maximal(D,6) and connected(D)
    info=[]
    for a in range(6):
        ms=[b for x,b in m if x==a]+[x for x,b in m if b==a]
        if ms:
            info.append((a,ms,len(a_edges(D,a)),sorted(len(v) for v in cells(D,a).values())[:3]))
    print(len(D),m,info,flush=True)
    a=info[0][0]; cs=cells(D,a); s=min(cs,key=lambda s:len(cs[s]))
    E=clone(D,a,6,s,1); print('  clone',len(E),is_cd(E,7),is_maximal(E,7),connected(E))
