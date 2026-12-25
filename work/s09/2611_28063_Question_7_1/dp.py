# exact a_n,b_n by insertion DP on ranks of last k-1 entries; k=3,4
import sys
from itertools import permutations
from collections import defaultdict
def st(x):
    s=sorted(x); return tuple(s.index(v)+1 for v in x)
def run(A,N):
    k=len(A);B=(A[-1],)+A[:-1]
    cur=defaultdict(int)
    for p in permutations(range(k-1)): cur[p]=1
    res={}; alpha={k-1:len(cur)}
    for n in range(k-1,N):
        nx=defaultdict(int);a=b=0
        for s,c in cur.items():
            for r in range(n+1):
                t=tuple(v+(v>=r) for v in s)+(r,)
                q=st(t)
                if q==A:a+=c
                elif q==B:b+=c
                else: nx[t[1:]]+=c
        cur=nx; res[n+1]=(a,b); alpha[n+1]=sum(cur.values())
    return res,alpha
if __name__=="__main__":
    for k,N in((3,40),(4,18)):
        for A in permutations(range(1,k+1)):
            if A>tuple(k+1-x for x in A): continue
            r,al=run(A,N)
            print(A,[r[n][1]-r[n][0] for n in range(k+1,k+6)],"allpos",all(r[n][1]>r[n][0] for n in range(k+1,N+1)),"ratio b/a",round(r[N][1]/r[N][0],4),"rho",round(al[N]/al[N-1]/N,5), "max hazard ratio",round(max(n*al[n-1]/al[n] for n in range(k,N+1)),5))
