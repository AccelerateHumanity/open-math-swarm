from common import *
from collections import defaultdict
def flatchain(R,c):
    T=0
    for j,b in enumerate(c):
        U=T|mask(b)
        if R[U]!=j+1 or any(R[T|1<<(e-1)]!=j+1 for e in b): return 0
        T=U
    return 1
def match(d):
    cols=defaultdict(list)
    for pi in maxmin(d): cols[len(pi)].append(pi[::-1])
    rows=defaultdict(list)
    for ch in nested(d):
        R=rankfn(d,ch); rows[R[-1]].append((ch,R))
    for r in cols:
        ent=[{j for j,c in enumerate(cols[r]) if flatchain(R,c)} for ch,R in rows[r]]
        alive=set(range(len(ent)));rd=0
        while alive:
            one=[i for i in alive if len(ent[i])==1]
            assert one
            rd+=1;kill=set()
            for i in one:
                j=next(iter(ent[i])); kill.add(j);alive.discard(i); yield r,rd,rows[r][i][0],cols[r][j]
            for i in alive: ent[i]-=kill
