# marked model. N=n+1 sites, K=N+s-1 cells. phi(w)=sum over marks of F(P), P = cells of the excess edges.
import numpy as np, sys, itertools
from spectra import words
from cand import rule
def excess_sets(w):
    """all index sets P over the markings of w"""
    res=[()]; t=0; i=0
    for c,a in w:
        if a: res=[P+tuple(e+i for e in range(t+1,t+c)) for P in res]
        else:
            res=[P+tuple(x+i for x in range(t+1,t+c+1) if x!=t+q) for P in res for q in range(1,c+1)]
            i+=1
        t+=c
    return res
# 1_a at sites u+1..u+a with i marks before: cells u+1+i..u+a+i minus the mark cell
def worst(N,s,k,F):
    W=words(N,N-k,N-k-s); val={w:sum(F(P) for P in excess_sets(w)) for w in W}
    best=(9e9,None);bc=(9e9,None)
    for w in W:
        dg,mv=rule(w); q=(dg*val[w]-sum(val[v] for v in mv))/val[w]
        contact=any(w[i][1]==0==w[i+1][1] for i in range(len(w)-1))
        if contact: bc=min(bc,(q,w))
        else: best=min(best,(q,w))
    return best,bc,len(W)
if __name__=="__main__":
    fmt=lambda w: "-" if w is None else " ".join("1X"[a]+str(c) for c,a in w)
    print("(I) s=1, h=sin(pi p/(N+1))")
    for N in range(3,11):
        lam=2-2*np.cos(np.pi/(N+1)); th=np.pi/(N+1)
        print(N,[round(worst(N,1,k,lambda P:sum(np.sin(th*p) for p in P))[0][0]/lam,4) for k in range(1,min(N,6))])
    print("(II) pairs")
    for N in range(4,int(sys.argv[1])+1):
        lam=2-2*np.cos(np.pi/(N+1))
        for s in range(2,N-1):
            for k in range(2,min(N-s,5)+1):
                K=N+s-1; W=words(N,N-k,N-k-s)
                if not W or len(W)>6000: continue
                o=[]
                for sh in (0,.5,1,2):
                    th=np.pi/(K+1+sh)
                    F=lambda P: sum(np.sin(th*P[i])*np.sin(th*(K+1-P[j])) for i in range(len(P)) for j in range(i+1,len(P)))
                    b,c,_=worst(N,s,k,F); o.append(f"sh{sh}: {b[0]/lam:.3f}/{c[0]/lam:.2f}")
                print("N",N,"s",s,"k",k,*o,"|",fmt(b[1]),flush=True)
