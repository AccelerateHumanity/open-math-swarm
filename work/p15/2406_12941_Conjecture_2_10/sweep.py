# exact: mpf_{m,n}(t) by DP on the ordered list of occupied spots
import sys
from collections import defaultdict
def seq(n,t,M):
    cur={():1}; out=[1]
    for i in range(M):
        nx=defaultdict(int)
        for st,w in cur.items():
            occ=set(st); a=0
            for s in range(1,n+1):
                a+=1
                if s in occ: continue
                ns=(st+(s,))
                if len(ns)>t: ns=ns[1:] if t>0 else ()
                nx[ns]+=w*a; a=0
        cur=nx; out.append(sum(cur.values()))
    return out
N=int(sys.argv[1]);M=int(sys.argv[2])
for n in range(1,N+1):
    T=[seq(n,t,M) for t in range(0,n+1)]
    bad=[(m,t) for t in range(n) for m in range(M+1) if T[t+1][m]>T[t][m]]
    eq=[(m,t) for t in range(n) for m in range(t+2,M+1) if T[t+1][m]==T[t][m]!=0]
    print(n,"viol",bad[:5],"eq",eq[:8],[round(T[t][M]/max(1,T[t][M-1]),4) for t in range(n)],flush=True)
