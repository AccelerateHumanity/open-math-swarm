# gcd of the summands h_lambda computed with sympy, 1<=n<=14 (PROOF review)
from sympy import symbols, Poly, gcd, ZZ

x=symbols('x')
def parts(n,k):
    if k==0: yield (n,); return
    for c in range((n>>k)+1):
        for r in parts(n-(c<<k),k-1): yield r+(c,)
for n in range(1,15):
    K=n.bit_length()-1; g=Poly(0,x,domain=ZZ)
    for la in parts(n,K):
        h=Poly(1,x,domain=ZZ)
        for j in range(K+1): h*=Poly(1+x**(1<<j),x,domain=ZZ)**((n>>j)-la[j])
        g=gcd(g,h)
    assert g.as_expr() in (1,-1),(n,g)
print("gcd = 1 for 1<=n<=14")
