# Hilton: threshold for H (C_l-free, hamiltonian, nonbipartite, e >= n^2/4-n+l+1) against averaging bound from ex(2l-1,C_l) ~ friendship-of-cliques value
from math import comb
for l in (6,8,10):
    n0=2*l-1; q,r=divmod(n0-1,l-2); ex=q*comb(l-1,2)+comb(r+1,2)
    ex=max(ex,(l//2-1)*(n0-l//2+1)+comb(l//2-1,2)); b=ex; bad=[]
    for n in range(n0,500):
        if n>n0: b=b*n//(n-2)
        if b>=n*n//4-n+l+1: bad.append(n)
    print(l,"ex guess at",n0,ex,"n not excluded by averaging:",bad)
