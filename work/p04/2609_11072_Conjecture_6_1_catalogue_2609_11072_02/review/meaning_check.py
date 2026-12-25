# Independent check of the literal definition: G = coefficients of (x/log(1+x))^l.
# l <= 5: exact rationals (Fraction), directly inverting log(1+x)/x as in the Lean file.
# l <= 8: mpmath-free integer fixed point is avoided; python-flint exact fmpq_series / arb.
from fractions import Fraction as F
def inv(a,N):
    b=[F(1)]
    for n in range(1,N): b.append(-sum(a[k]*b[n-k] for k in range(1,n+1)))
    return b
def mul(a,b,N): return [sum(a[i]*b[n-i] for i in range(n+1)) for n in range(N)]
N=175   # beyond the paper's own bounds n2(3)=16, n2(4)=52, n2(5)=168
a=[F((-1)**n,n+1) for n in range(N)]
g=inv(a,N); print("l=1:",[str(x) for x in g[:5]])
p=g
for l in range(1,6):
    if l>1: p=mul(p,g,N)
    bad=[n for n in range(1,N) if (-1)**(n-1)*p[n]<=0]
    print(l,"last n<%d with wrong sign or zero:"%N,bad[-1] if bad else 0,"=> Gr =",(bad[-1] if bad else 0)+1,
          "zeros:",[n for n in range(1,N) if p[n]==0],"0.47*3^l=%.2f 0.477*3^l=%.2f"%(.47*3**l,.477*3**l))
try:
    from flint import arb,arb_series,ctx
    for l,n2 in ((6,519),(7,1548),(8,4514),(9,12944),(10,36685)):
        ctx.cap=n2+1; ctx.prec=600
        s=(1/arb_series([arb((-1)**n)/(n+1) for n in range(n2+1)]))**l
        und=[];last=0
        for n in range(1,n2+1):
            v=s[n]*(-1)**(n-1)
            if v>0: continue
            last=n
            if not v<0: und.append(n)
        print(l,"Gr =",last+1,"(range up to paper's n2=%d)"%n2,"undecided:",und,"0.47*3^l=%.2f 0.477*3^l=%.2f"%(.47*3**l,.477*3**l))
except ImportError: print("no flint")
