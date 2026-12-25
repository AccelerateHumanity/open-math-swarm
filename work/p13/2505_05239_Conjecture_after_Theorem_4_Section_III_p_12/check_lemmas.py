# float sanity checks of the analytic reduction (not part of the rigorous proof, which is by hand + verify_exact.py)
import math
def stuff(q,k):
    T=[1.0]
    for i in range(1,k-1): T.append(T[-1]*(q-1)/(q-1-i))
    S=sum(T[1:]); L=(q-1)/((q-1)+q*S)
    Sig=sum(T); assert L<1/Sig
    km=[]
    c=1.0
    for j in range(0,k-1):
        c*=(q-j)/q; m=k-1-j; x=q-j
        v=c*math.log(x/m)/math.log(q); km.append(v)
        if j>=1:
            assert abs(c-(1-1/q)**j/T[j-1])<1e-9*c
            assert sum(T[j-1:])>=(m+1)*T[j-1]*(1-1e-12)
            if q>=50: assert (1-1/q)**j*(m+1)*math.log(x/m)>=math.log(q)
        elif q>=50: assert (k-1)*math.log(q/(k-1))>=math.log(q)
    return L,min(km)
worst=10
for q in range(3,1200):
    for k in range(3,(q+3)//2+1):
        L,K=stuff(q,k); worst=min(worst,K/L)
print("all asserts ok; min KM/L over q<1200:",worst)
for k in [200,500,1000,2000]:
    q=2*k-3; L,K=stuff(q,k); print(k,q,L,K,K/L)
