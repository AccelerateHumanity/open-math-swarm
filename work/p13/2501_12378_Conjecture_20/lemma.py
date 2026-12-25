import numpy as np, itertools
from spectra import words
from cand import rule
# (a) block lemma: K cells, theta=pi/(K+2), G(e,f)=sin(th*min) sin(th*(K+1-max)); block cells y+1..y+q inside 1..K, neighbours y, y+q+1
wx=9;w1=9
for K in range(2,60):
    th=np.pi/(K+2); lam=2-2*np.cos(th)
    G=lambda e,f: np.sin(th*min(e,f))*np.sin(th*(K+1-max(e,f)))
    T=np.array([[G(e,f) for f in range(K+2)] for e in range(K+2)])
    for q in range(2,K+1):
        for y in range(0,K-q+1):
            c=slice(y+1,y+q+1); B=T[c,c]; S=B.sum()-np.trace(B)
            R=2*S-(q-1)*(T[y,c].sum()+T[y+q+1,c].sum())
            rr=R/(lam*S)
            if q==2: wx=min(wx,rr)
            else: w1=min(w1,rr); 
print("min R/(lam S): q=2:",wx," q>=3:",w1)
# (b) exact generator formula: M phi = sum over marks sum_{e!=f} w_e(2G(e,f)-G(y-,f)-G(y+,f)) + surplus terms
rng=np.random.default_rng(1)
def marked(w):
    """yield list of (cells, isone, y-, y+) for each marking"""
    s=sum(1 for c,a in w if a==0)
    for marks in itertools.product(*[range(1,c+1) for c,a in w if a==0]):
        t=0;i=0;o=[]
        for c,a in w:
            if a: o.append(([e+i for e in range(t+1,t+c)],0,t+i,t+c+i))
            else:
                o.append(([x+i for x in range(t+1,t+c+1) if x!=t+marks[i]],1,t+i,t+c+i+1)); i+=1
            t+=c
        yield o
err=0;cnt=0
for N,s,k in [(5,1,2),(6,2,2),(6,2,3),(7,3,2),(7,2,3),(7,1,3),(6,1,4),(7,3,3)]:
    K=N+s-1; A=rng.normal(size=(K+2,K+2)); A=A+A.T
    W=words(N,N-k,N-k-s)
    phi={w:sum(sum(A[e,f] for e,f in itertools.combinations(sorted(sum((x[0] for x in m),[])),2)) for m in marked(w)) for w in W}
    for w in W:
        dg,mv=rule(w); lhs=dg*phi[w]-sum(phi[v] for v in mv); n=len(w); rhs=0
        def blocked(i,side): # line end or contact of two 1-letters
            j=i+side
            return j<0 or j>=n or (w[i][1]==0 and w[j][1]==0)
        for i in range(n):
            for side in (-1,1):
                if blocked(i,side): rhs+=(w[i][0]-1)*(1 if w[i][1] else .5)*phi[w]
        rhs+=sum(1 for i in range(n-1) if w[i][1]==0==w[i+1][1])*phi[w]
        for m in marked(w):
            P=sum((x[0] for x in m),[])
            for i,(cells,one,ym,yp) in enumerate(m):
                for side,y in ((-1,ym),(1,yp)):
                    if blocked(i,side): continue
                    for e in cells:
                        for f in P:
                            if f!=e: rhs+=(.5 if one else 1)*(A[e,f]-A[y,f])
        err=max(err,abs(lhs-rhs)); cnt+=1
print("generator formula, random symmetric G: max error",err,"over",cnt,"words")
