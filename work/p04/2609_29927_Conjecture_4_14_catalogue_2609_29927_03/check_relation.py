# checks: (1) sum_{pi, i in last}(-1)^l g(pi) indep. of i  (2) expansion decreases, hence straightening, on all loopless nested matroids
from common import *
def key(pi):
    return (len(pi),sum(b[-1]-b[0] for b in pi),
            -sum(1 for i in range(len(pi)) for j in range(i+1,len(pi)) for a in pi[i] for b in pi[j] if a<b))
import sys
for d in range(2,int(sys.argv[1])+1):
    comps=list(setcomps(range(1,d+1)))
    col={}
    Rs=[rankfn(d,ch) for ch in nested(d)]
    for pi in comps: col[pi]=[generic(R,pi) for R in Rs]
    nr=0
    for pi in comps:
        t=next((t for t in range(len(pi)-1) if pi[t][-1]<pi[t+1][0]),None)
        if t is None: continue
        L,H=pi[t],pi[t+1]; S=L+H; k,k1=L[-1],H[0]
        tot=[0]*len(Rs)
        for tau in setcomps(S):
            c=(-1)**len(tau)*((k1 in tau[-1])-(k in tau[-1]))
            if c==0: continue
            q=pi[:t]+tau+pi[t+2:]
            if q!=pi: assert key(q)>key(pi)
            else: assert c==1
            tot=[a+c*b for a,b in zip(tot,col[q])]
        assert not any(tot); nr+=1
    print(d,"non-max-min compositions straightened:",nr,"of",len(comps),flush=True)
