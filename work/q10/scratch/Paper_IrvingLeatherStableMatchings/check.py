# independent brute force from the definition of stability, checked on random profiles and the best profiles in the logs
import itertools,glob,subprocess,sys
def cnt(M,W):
    n=len(M);c=0
    def rec(m,mu,used):   # prune only pairs already decided
        nonlocal c
        if m==n:
            inv=[0]*n
            for i,w in enumerate(mu): inv[w]=i
            c+=not any(mu[i]!=w and M[i][w]<M[i][mu[i]] and W[w][i]<W[w][inv[w]] for i in range(n) for w in range(n)); return
        for w in range(n):
            if used>>w&1: continue
            if all(not(M[m][mu[k]]<M[m][w] and W[mu[k]][m]<W[mu[k]][k]) and not(M[k][w]<M[k][mu[k]] and W[w][k]<W[w][m]) for k in range(m)): rec(m+1,mu+[w],used|1<<w)
    rec(0,[],0); return c
seen=set()
for f in sorted(glob.glob('*.log')):
    for l in open(f):
        if l.startswith('BEST') and '||' in l:
            n=int(l.split('n=')[1].split()[0]); v=int(l.split()[1])
            if (n,v) in seen: continue
            seen.add((n,v)); a,b=l.split('|',1)[1].split('||')
            P=[[list(map(int,r.split())) for r in x.split('/') if r.strip()] for x in(a,b)]
            assert all(sorted(r)==list(range(n)) for x in P for r in x) and [len(x) for x in P]==[n,n]
            print(f,n,v,cnt(*P),flush=True)
