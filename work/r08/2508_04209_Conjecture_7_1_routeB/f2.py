import numpy as np, sys, time, networkx as nx
exec(open('ftest.py').read().split("mn=9")[0].replace("def F(","def F0("))
def CC(P,A,k):
    n=len(A); p=np.diag(P); o=np.argsort(-p); s=0
    for r in range(1,n):
        ds=p[o[r-1]]-p[o[r]]
        if ds<=0: continue
        U=o[:r]; S=o[r:]; e=A[np.ix_(U,S)]
        s+=ds*2*(np.maximum(k-(r-1)-e.sum(1),0).sum()+np.maximum(e.sum(0)-k,0).sum())
    s+=p.min()*2*n*max(k-(n-1),0)
    return s
F=lambda P,A:F0(P,A)+CC(P,A,int(round(np.trace(P))))
exec("mn=9"+open('ftest.py').read().split("mn=9")[1].replace("S-F(P,A)>-1e-8","S-F(P,A)>-1e-8,(S,F(P,A),n,k)"))
