# Independent check of the finite range: exact rationals for sizes, integer arithmetic for the potential.
import json
from fractions import Fraction as F
from math import factorial,floor
L=[(int(a),int(b),k,tuple(F(str(x)) for x in p)) for f in("ranges2.json","ranges.json") for a,b,k,p in json.load(open(f))]
L.sort(); reach=L[0][0]-1
for a,b,k,(r,g,t) in L:
    assert a<=reach+1; reach=max(reach,b)
    # potential: r*C(b,k)*(1+g)^k < r^(k(k-1)/2), with C(b,k) computed exactly
    c=1
    for i in range(k): c=c*(b-i)//(i+1)
    assert r*c*(1+g)**k < r**(k*(k-1)//2)
    M=a;D=1;eta=3-r;assert 2<r<3 and g>0
    for i in range(k):
        T=(1+1/g)*M/eta; bad=floor(2*T/(t+1))
        B=((r-1)*(M-2-D)-M/g)/r
        m=B-bad; M=-((-m.numerator)//m.denominator); D+=t; assert M>=1
print("verified all n in [%d, %.4e]"%(L[0][0],reach), len(L),"intervals; k range",min(x[2] for x in L),max(x[2] for x in L))
r,g,t=F('2.8'),100,2000
# tail k>=301: check directly for some k with N=ceil(r^((k-2)/2)) (squared comparison), and the analytic inequality at k=301
print(3**158<10**76, L[0][0]<3**158, factorial(300)>101**300*3, 0.634**301*2.8**(299/2), 3*(2000*301+3)+1)
