# Numerical check of the counterexample: g_t(x)=t x/(1-x+t x), t_n=q_{v2(n)}, f_n=g_{t_n/t_{n-1}}.
import random
from fractions import Fraction as Q
def g(t,x): return t*x/(1-x+t*x)
q=[];s=2
while len(q)<400:                      # enumeration of positive rationals (repetitions allowed)
    q+=[Q(a,s-a) for a in range(1,s)]; s+=1
v=lambda n:(n&-n).bit_length()-1
t=lambda n:Q(1) if n==0 else q[v(n)]
random.seed(1)
for _ in range(20):                    # exact: f_n o ... o f_1 = g_{t_n}
    x0=x=Q(random.randint(0,50),50)
    for n in range(1,300):
        x=g(t(n)/t(n-1),x); assert x==g(t(n),x0)
for _ in range(100000):                # Lipschitz constant 9/4 on [1/3,2/3], uniformly in t
    a,b=(random.uniform(1/3,2/3) for _ in "ab"); T=10**random.uniform(-6,6)
    assert abs(g(T,a)-g(T,b))<=2.25*abs(a-b)+1e-12
for j in range(8):                     # each value q_j recurs with gap exactly 2^(j+1)
    A=[n for n in range(1,5000) if v(n)==j]
    assert A[0]==2**j and all(b-a==2**(j+1) for a,b in zip(A,A[1:]))
L=4                                    # each cell of a 4x4 grid is reached by one of these 400 q_j
for i in range(L):
    for k in range(L):
        x=Q(2*i+1,2*L); assert any(Q(k,L)<g(s,x)<Q(k+1,L) for s in q)
print("all checks passed")
