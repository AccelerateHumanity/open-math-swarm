# Exact checks: (1) brute force of the density from the definition of P(v), against the formula;
# (2) monotonicity of T(w)=Dt(w)/s^w, where Dt=(w+1)(w+2)(Dev(w+1)-Dev(w)); (3) crossing point.
from fractions import Fraction as F
from itertools import product
def prim(s,n):
    P=[0]*(n+1)
    for i in range(1,n+1): P[i]=s**i-sum(P[d] for d in range(1,i) if i%d==0)
    return P
def Dt(P,s,w): return -w*P[w+1]+sum(P[p]*s**(w-p)*((w-2*p+2)*s-w+2*p) for p in range(1,w+1))
def dev_list(s,n):
    P=prim(s,n+1); D=[F(0),F(0)]
    for w in range(1,n): D.append(D[-1]+F(Dt(P,s,w),(w+1)*(w+2)))
    return P,D
def brute(s,k,w):
    tot=F(0)
    for v in product(range(s),repeat=w+k):
        K=[v[i:i+k] for i in range(w+1)]
        tot+=F(1 if K[-1] in K[:-1] else 2,len(set(K)))
    return tot/s**(w+k)
if __name__=="__main__":
    for s in (2,3,4):
        P,D=dev_list(s,9)
        for k in range(1,9):
            for w in range(1,k+1):
                if s**(w+k)<=70000: assert brute(s,k,w)==F(2,w+1)+D[w]/s**(w+k),(s,k,w)
    for s in list(range(2,41))+[60,100]:
        n=max(60,3*s+30); P,D=dev_list(s,n)
        T=[None]+[F(Dt(P,s,w),s**w) for w in range(1,n)]
        up=[w for w in range(1,n-1) if T[w+1]>=T[w]]
        first=min(w for w in range(2,n) if D[w]<0)
        assert all(D[w]>0 for w in range(2,first)) and all(D[w]<0 for w in range(first,n))
        lastpos=max(w for w in range(1,n) if T[w]>0)
        print(s,"crossing",first,first-2*s,"last Delta>0",lastpos,"T increases at",up)
