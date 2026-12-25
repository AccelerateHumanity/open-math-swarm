# E_q(N) = dim{(a,b) in (Lambda^q W)^2 : w_k a + w_{k+1} b = 0 (k<N), w_N a = 0},  dim W = N.
import sys
from itertools import combinations
from fractions import Fraction
def rank_mod(rows,p=1000003):
    rows=[dict(r) for r in rows if r]; piv={}; r=0
    for c in rows:
        while c:
            k=max(c)
            if k not in piv:
                inv=pow(c[k],-1,p); piv[k]={a:v*inv%p for a,v in c.items()}; r+=1; break
            q=c[k]
            for a,v in piv[k].items():
                w=(c.get(a,0)-q*v)%p
                if w: c[a]=w
                else: c.pop(a)
    return r
def wedge(i,J):  # w_i ^ e_J -> (sign, J')
    if i in J: return None
    s=sum(1 for j in J if j<i); return ((-1)**s, tuple(sorted(J+(i,))))
def E(N,q,p=1000003):
    basis=list(combinations(range(1,N+1),q)); nb=len(basis)
    # unknowns: a_J (idx J), b_J (idx nb+J). equations: for each k, each J' of size q+1
    eqs={}
    for k in range(1,N+1):
        for t,J in enumerate(basis):
            for (var,wi) in ((t,k),(nb+t,k+1)):
                if wi>N: continue
                r=wedge(wi,J)
                if r is None: continue
                s,J2=r; key=(k,J2)
                eqs.setdefault(key,{}); eqs[key][var]=(eqs[key].get(var,0)+s)%p
    return 2*nb-rank_mod(list(eqs.values()),p)
if __name__=="__main__":
    for N in range(1,int(sys.argv[1])+1):
        print(N,[E(N,q) for q in range(N+1)],flush=True)
