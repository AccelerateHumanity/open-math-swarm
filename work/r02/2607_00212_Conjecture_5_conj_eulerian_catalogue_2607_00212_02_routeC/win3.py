# as win.py, but win = some colouring with exactly two reversal edges at known exact edges a,b (difference 1 mod 3)
import itertools,sys,functools
import arc
M=1
@functools.lru_cache(None)
def win(L):
    n=len(L); pre=[0]
    for v,(r,e) in L: pre.append(pre[-1]+r)
    ex=[]
    for i in range(n):
        if L[i][1][1]: ex.append((i,0,pre[i],(i,(i+1)%n)))
        else: ex.append((i,0,pre[i],(i,))); ex.append((i,1,pre[i+1]-1,((i+1)%n,)))
    for A,B in itertools.combinations(ex,2):
        if (B[2]-A[2])%3!=(2*M)%3: continue
        sg=lambda x: -1 if A[:2]<x<=B[:2] else 1   # sign of a step located just after edge-slot order x
        fst=[0]*n; lst=[0]*n; miss={}
        for i in range(n):
            s=-1 if A[0]<i<=B[0] else 1            # step at position i (after all slots of gap i-1)
            if i: fst[i]=(lst[i-1]+s)%3
            if L[i][1][1]: g=1
            else: g=-1 if (A[:2]<=(i,0) and B[:2]>=(i,1)) else 1   # interior of gap i
            lst[i]=(fst[i]+g*(L[i][1][0]-1))%3
        for i in range(n):
            assert (fst[i]-lst[i-1])%3
            miss.setdefault(L[i][0],set()).add((-lst[i-1]-fst[i])%3)
        ok=True
        for Q in (A,B):
            c=fst[Q[0]] if Q[1]==0 else lst[Q[0]]
            # colour on both sides of the reversal edge
            s=(1 if Q is A else -1); i=(c-s)%3
            if not any(i in miss[L[q][0]] for q in Q[3]): ok=False; break
        if ok: return True
    return False
arc.win=win
from win import mk
if __name__=="__main__":
  for k in map(int,sys.argv[2:]):
    c={};ex=[]
    for f in itertools.product(range(3),repeat=k):
        for p in itertools.permutations(range(k)):
            r=arc.wins(mk(k,f,p),int(sys.argv[1])); c[r]=c.get(r,0)+1
            if r is None: ex.append((f,p))
            if r==0 and k>5: pass
    print(k,c,len(ex),ex[:12],flush=True)
