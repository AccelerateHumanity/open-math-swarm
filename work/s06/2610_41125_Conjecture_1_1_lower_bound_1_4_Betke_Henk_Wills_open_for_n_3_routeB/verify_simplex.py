# exact check: #{x,y,z>=1 : x/p+y/q+z/r<1} >= (p-1)(q-2)(r-3)/6 and >= slice-sum bound S, rational p>=q>=r>=3
from fractions import Fraction as F
import random, math
def count(p,q,r):
    c=0;z=1
    while F(z)/r<1:
        y=1
        while F(z)/r+F(y)/q<1:
            s=1-F(z)/r-F(y)/q; c+=math.ceil(p*s)-1; y+=1
        z+=1
    return c
def slicesum(p,q,r):
    S=F(0);j=1
    while True:
        u=1-F(j)/r
        if q*u<2: break
        S+=(q*u-2)*(p*u-1)/2; j+=1
    return S
random.seed(7); worst=None; n=0
for it in range(6000):
    den=random.choice([1,2,3,4,5,7,10,16,100])
    v=sorted([F(random.randint(3*den,random.choice([5,9,15])*den),den) for _ in range(3)],reverse=True)
    p,q,r=v; T=(p-1)*(q-2)*(r-3)/6; S=slicesum(p,q,r); C=count(p,q,r)
    assert C>=S>=T, (p,q,r,C,S,T); n+=1
    if T>0:
        rt=C/T
        if worst is None or rt<worst[0]: worst=(rt,p,q,r)
print("checked",n,"min count/target",float(worst[0]),worst[1:])
