# Independent check of r_n = e_n - e_{n//2}/2 in coordinates (exact rationals + SVD).
from fractions import Fraction as F
import numpy as np
for k in range(1,11):
    N=2**k
    W=np.zeros((N,N))            # column n is W b_n = b_{n//2}/2 (span b_0..b_{N-1} is W-invariant)
    for n in range(N): W[n//2,n]=.5
    # W W* = (1/2) I on b_0..b_{N/2-1}, exactly
    assert (W@W.T==np.diag([.5]*(N//2)+[0]*(N-N//2))).all()
    s=np.linalg.svd(np.eye(N)-W,compute_uv=False)
    assert 1-2**-.5-1e-12<=s[-1] and s[0]<=1+2**-.5+1e-12
    c=[F(0),F(1)]                # solve c_n - c_{n//2}/2 = delta_{n,1}
    for n in range(2,N): c.append(c[n//2]/2)
    assert all(c[n]==F(1,2**(n.bit_length()-1)) for n in range(1,N))
    d=[c[n]-c[n//2]/2 for n in range(N)]
    assert d==[F(int(n==1)) for n in range(N)]
    assert sum(c)==k and sum(x*x for x in c)==2-F(1,2**(k-1))
    print(N,"l1",sum(c),"l2^2",float(sum(x*x for x in c)),"sv",s[-1],s[0])
# halving map preserves partial sums over dyadic-closed ranges: sum_{n<2M} c[n//2]/2 = sum_{m<M} c[m]
import random
for M in (1,2,7,50):
    c=[F(random.randint(-9,9),random.randint(1,9)) for _ in range(M)]
    assert sum(c[n//2]/2 for n in range(2*M))==sum(c)
print("all ok")
