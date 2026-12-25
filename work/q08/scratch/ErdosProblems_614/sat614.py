# Max edges of H on n vertices such that no (k+2)-set induces min degree >=2 (H = complement of G).
import sys, itertools, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
def solve(n,k,m):
    c=[0]
    def nv(): c[0]+=1; return c[0]
    e={}
    for i,j in itertools.combinations(range(n),2): e[i,j]=e[j,i]=nv()
    cl=[]
    for S in itertools.combinations(range(n),k+2):
        w=[nv() for _ in S]; cl.append(w)
        for v,x in zip(S,w):
            for a,b in itertools.combinations([u for u in S if u!=v],2):
                cl.append([-x,-e[v,a],-e[v,b]])
    # symmetry: adjacent-row lexicographic order (rows i,i+1 ignoring columns i,i+1), valid
    for i in range(n-1):
        cols=[j for j in range(n) if j not in(i,i+1)]
        eq=None
        for j in cols:
            a,b=e[i,j],e[i+1,j]   # want row i >= row i+1
            pre=[] if eq is None else [-eq]
            cl.append(pre+[a,-b])
            ne=nv(); cl.append(pre+[-a,-b,ne]); cl.append(pre+[a,b,ne]); eq=ne
    lits=[e[i,j] for i,j in itertools.combinations(range(n),2)]
    ce=CardEnc.atleast(lits,m,top_id=c[0],encoding=EncType.seqcounter)
    s=Cadical153(bootstrap_with=cl+ce.clauses)
    if not s.solve(): return None
    M=set(x for x in s.get_model() if x>0)
    H=[(i,j) for i,j in itertools.combinations(range(n),2) if e[i,j] in M]
    for S in itertools.combinations(range(n),k+2):
        assert any(sum((min(v,u),max(v,u)) in H for u in S if u!=v)<=1 for v in S)
    return H
if __name__=="__main__":
    K=int(sys.argv[1]);
    for n in range(K+2,int(sys.argv[2])+1):
        F=K*(K+1)//2+n-K-1; m=F; t=time.time(); H=None
        while True:
            h=solve(n,K,m)
            if h is None: break
            H=h; m=len(h)+1
        print(f"k={K} n={n} max={m-1} F={F} f={n*(n-1)//2-m+1} {time.time()-t:.1f}s",H if m-1>F else "",flush=True)
