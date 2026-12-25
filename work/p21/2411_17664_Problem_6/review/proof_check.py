"""Exact finite recheck of the example (reviewer: PROOF). Blocks on span(e_-n, e_n)."""
from fractions import Fraction as F
def w(i): return F(i) if i>0 else (F(1) if i==0 else F(1,-i))
N=300
R=range(-N,N+1)
assert all(w(i)*w(-i)==1 for i in R)
T=lambda f:{i:w(i)*f[-i] for i in f}          # real scalars
S=lambda g:{i:w(-i)*g[-i] for i in g}         # claimed adjoint
C=lambda f:{i:f[-i] for i in f}               # conjugation (conj trivial on reals)
def e(j): return {i:F(int(i==j)) for i in R}
ip=lambda f,g:sum(f[i]*g[i] for i in f)
for j in range(-N,N+1,7):
    f=e(j)
    assert T(f)=={i:(w(-j) if i==-j else F(0)) for i in R}
    assert T(T(f))==f and T(T(T(f)))==T(f) and C(S(C(f)))==T(f)
import random
random.seed(1)
for _ in range(20):
    f={i:F(random.randint(-9,9)) for i in R}; g={i:F(random.randint(-9,9)) for i in R}
    assert ip(T(f),g)==ip(f,S(g)) and ip(C(f),C(g))==ip(g,f) and C(S(C(f)))==T(f)
# complex-scalar check of C T* C = T, using Gaussian integers on a small block
for n in range(1,50):
    f={-n:complex(2,3),n:complex(-1,5)}; h={i:f[-i].conjugate() for i in f}
    k={i:float(w(-i))*h[-i] for i in h}; l={i:k[-i].conjugate() for i in k}
    assert all(abs(l[i]-float(w(i))*f[-i])<1e-9 for i in f)
# f(i)=1/i is square summable, but (Tf)(i) = -1 for i>0
f={i:(F(1,i) if i else F(0)) for i in R}
assert all(T(f)[i]==-1 for i in range(1,N+1))
assert float(ip(f,f))<3.29                    # 2*zeta(2)=3.2898...
print("all checks passed")
