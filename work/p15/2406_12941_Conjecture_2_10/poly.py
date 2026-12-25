import sympy as sp, sys
from sched import allcounts
x=sp.symbols('n')
for m in range(2,6):
    D={k:allcounts(k,m) for k in range(1,2*m+2)}
    for s in D[1]:
        pts=[(k,D[k][s]) for k in range(m,2*m+2)]
        P=sp.expand(sp.interpolate(pts,x))
        A=sp.zeros(m)
        for i,t in enumerate(s):
            for j in range(i-t,i): A[i,j]=A[j,i]=1
        C=sp.expand((x*sp.eye(m)-A).det())
        lowest=min([k for k in range(1,m+1) if all(P.subs(x,r)==D[r][s] for r in range(k,m+1))])
        print(s,P,"| char:",C if C!=P else "same","| valid from n=",lowest)
