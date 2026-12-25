"""Second check, independent of the pencil lemma: A = K[S]/(t^m) standard graded with
A_1 = <x_i : i in [1,m-1] minus {n,n+1}>, A_2 = <u,v>, x_i x_j = u if i+j=n, v if i+j=n+1, else 0.
beta_{p,p+2} = dim coker(Lambda^{p+1}V (x) A_1 -> Lambda^p V (x) A_2) computed by sparse rank mod p,
beta_{p,p+1} from the Hilbert series; compared with Conjecture 6.1 and with the closed form
beta_{p,p+2} = (n-1)C(m-n-2,p-n+2) + 2C(m-n-2,p-n+1).  Usage: koszul_check.py MMAX prime..."""
import sys
from math import comb
from itertools import combinations
sys.path.insert(0,__import__('os').path.dirname(__file__))
from pencil import rank_mod
def C(a,b): return comb(a,b) if 0<=b<=a else 0
def conj(m,n,d):
    return 1 if d==0 else d*C(m-2,d+1)-2*C(m-3,d-1)+(n-1)*C(m-n,d-n+2)-(n-3)*C(m-n-1,d-n+1)
def run(m,n,P):
    A=[i for i in range(1,m) if i not in (n,n+1)]; e=len(A)
    def prod(i,j):
        return 0 if i+j==n else (1 if i+j==n+1 else None)
    Q=[]
    for p in range(e+1):
        idx={J:t for t,J in enumerate(combinations(range(e),p))}
        cols=[]
        for J in combinations(range(e),p+1):
            for j in range(e):
                c={}
                for s,a in enumerate(J):
                    r=prod(A[a],A[j])
                    if r is None: continue
                    key=2*idx[J[:s]+J[s+1:]]+r
                    c[key]=(c.get(key,0)+(1 if s%2==0 else -1))%P
                c={k:v for k,v in c.items() if v}
                if c: cols.append(c)
        Q.append(2*len(idx)-rank_mod(cols,P))
    # Hilbert series: sum_p (-1)^p (L_p t^{p+1} + Q_p t^{p+2}) = (1+e t+2t^2)(1-t)^e - 1
    h=[0]*(e+3)
    for a,ca in ((0,1),(1,e),(2,2)):
        for b in range(e+1): h[a+b]+=ca*C(e,b)*(-1)**b
    h[0]-=1
    L=[0]*(e+2)
    for p in range(1,e+1):   # coefficient of t^{p+1}: (-1)^p L_p + (-1)^{p-1} Q_{p-1}
        L[p]=(-1)**p*h[p+1]+Q[p-1]
    beta=[1]+[L[p]+Q[p] for p in range(1,e+1)]
    closed=[(n-1)*C(m-n-2,p-n+2)+2*C(m-n-2,p-n+1) for p in range(e+1)]
    return beta,Q==closed,[conj(m,n,d) for d in range(e+1)]
if __name__=="__main__":
    M=int(sys.argv[1])
    for P in map(int,sys.argv[2:]):
        for m in range(6,M+1):
            for n in range(4,m-1):
                b,ok,c=run(m,n,P)
                print(P,m,n,b,"closedQ" if ok else "Q-MISMATCH","OK" if b==c else "MISMATCH",flush=True)
