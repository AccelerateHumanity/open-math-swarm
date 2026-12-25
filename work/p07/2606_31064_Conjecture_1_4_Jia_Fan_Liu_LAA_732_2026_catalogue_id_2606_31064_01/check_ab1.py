"""Check of the a=b=1 theorem: lambda(I_r v M_s) vs lambda(I_r v M_0) for m=n-r<=60, via quotient matrices."""
import numpy as np
def lam(r,s,m):   # parts I_r, K_s, (s+1)K_1, K_k
    k=m-2*s-1
    Q=np.array([[0,s,s+1,k],[r,s-1 if s else 0,s+1,k],[r,s,0,0],[r,s,0,k-1 if k else 0]],float)
    keep=[i for i,z in enumerate([r,s,s+1,k]) if z]
    return max(np.linalg.eigvals(Q[np.ix_(keep,keep)]).real)
exc=set();mn=9
for m in range(2,61):
    for r in list(range(1,31))+[50,100,1000]:
        h=lam(r,0,m)
        for s in range(1,(m-1)//2+1):
            d=lam(r,s,m)-h
            if d>-1e-9: exc.add((m,s,r))
            else: mn=min(mn,-d)
print("m,s with lambda(M_s)>=lambda(M_0):",{(m,s) for m,s,r in exc}," for all r tested:",len(exc)==2*33, "smallest gap otherwise",mn)
