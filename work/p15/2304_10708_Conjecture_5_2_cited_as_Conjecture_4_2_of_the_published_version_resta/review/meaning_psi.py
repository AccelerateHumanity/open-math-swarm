"""Independent evaluation of the paper's Psi (Table 4) for small n."""
from math import comb
def parts(n,m):
    if n==0: yield (); return
    for a in range(min(n,m),0,-1):
        for r in parts(n-a,a): yield (a,)+r
def psi(l):
    c=[sum(x>=j for x in l) for j in range(1,(l[0] if l else 0)+1)]
    return comb(len(l),2)+sum(i*x for i,x in enumerate(l))+sum(a*b for a,b in zip(c,c[1:]))
for n in range(0,31):
    P=list(parts(n,n)); s=sum(map(psi,P)); t=len(P)*comb(n,2)
    print(n,t,s,t-s)
    assert (t-s>0)==(n>=7)
# Omega for single degree-1 polynomial, paper's Tables 5-7
for n in (3,4,5): print(n,[(l,comb(n,2)-psi(l)) for l in parts(n,n)])
