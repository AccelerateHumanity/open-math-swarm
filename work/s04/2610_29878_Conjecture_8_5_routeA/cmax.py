from math import sqrt
from fractions import Fraction as F
from itertools import combinations
def rep(typ,la):
    # spins of adjoint
    m={}
    def add(j,c=1): m[j]=m.get(j,0)+c
    for i,a in enumerate(la):
        # S^2 or L^2 of V_a (dim a): spins a-1,a-2,...,0 ; top a-1 symmetric
        for t in range(a):
            sym=(t%2==0)
            if sym==(typ=='C'): add(a-1-t)
        for b in la[i+1:]:
            for t in range(min(a,b)): add(F(a+b-2,2)-t)
    return m
def info(typ,la):
    m=rep(typ,la);N=sum(la)
    dim=sum(int(2*j+1)*c for j,c in m.items())
    hv={'C':N//2+1}.get(typ,N-2)
    x2=sum(F((a*a-1)*a,12) for a in la)
    if typ!='C': x2/=2
    r2=F(hv*dim,12); d0=sum(m.values())
    rx=sum(c*j*(j+1)/2 for j,c in m.items())/2
    return d0,r2,x2,rx,float(d0)-24*(sqrt(r2*x2)-float(rx)),{str(k):v for k,v in m.items()}
def dist(N,par):
    ps=[p for p in range(1,N+1) if p%2==par]
    for r in range(2,N+1):
        for c in combinations(ps,r):
            if sum(c)==N: yield tuple(reversed(c))
for n in range(3,9):
    for la in dist(2*n,0): i=info('C',la); print('C',n,la,i[0],i[1]/i[2],round(i[4],3),i[5] if n<5 else '')
for N in range(7,19):
    for la in dist(N,1):
        i=info('O',la)
        if N%2==0 and la==(N-1,1): print("principal D check")
        print('BD'[N%2==0],N//2,la,i[0],i[1]/i[2],round(i[4],3))
