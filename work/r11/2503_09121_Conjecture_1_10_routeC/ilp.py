# max |F|, F subset of A+B, |F cap (A+b)| <= Delta for all b in B; report |A+B|-|F| vs |A|+|B|-1-floor(5Delta/2)
import numpy as np, sys
from scipy.optimize import milp, LinearConstraint, Bounds
def best(A,B,Dl):
    SA=set(A); S=sorted({a+b for a in A for b in B}); idx={s:i for i,s in enumerate(S)}
    M=np.zeros((len(B),len(S)))
    for j,b in enumerate(B):
        for a in A: M[j,idx[a+b]]=1
    r=milp(-np.ones(len(S)),constraints=LinearConstraint(M,-np.inf,Dl),integrality=np.ones(len(S)),bounds=Bounds(0,1))
    F=[S[i] for i in range(len(S)) if r.x[i]>.5]
    return len(S),F
if __name__=="__main__":
    A=eval(sys.argv[1]); B=eval(sys.argv[2])
    for Dl in range(1,int(sys.argv[3])+1):
        T,F=best(A,B,Dl); val=T-len(F); conj=len(A)+len(B)-1-(5*Dl)//2
        print(Dl,"min|A+_R B|=",val,"conj bound",conj,"VIOLATION" if val<conj else "",F if val<conj else "",flush=True)
