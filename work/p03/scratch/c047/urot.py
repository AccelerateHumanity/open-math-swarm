import sys; sys.argv.append("u")
from flips import *
for t in ("A2","A3","A4","B3","D4","F4","H3"):
    n,M=cox(t);N,cov=covers(cambrian(t,tuple(range(n))));R=allorders(N,cov);u={}
    for x in R:
        out={a for a,b in R[x]};u[x]=[z for z in range(N) if z not in out][0]
    from math import lcm
    seen=set();cy=[]
    for x in u:
        if x in seen: continue
        c=0;y=x
        while y not in seen: seen.add(y);y=u[y];c+=1
        cy.append(c)
    print(t,"order of u",lcm(*cy),"cycle type",sorted(cy))
