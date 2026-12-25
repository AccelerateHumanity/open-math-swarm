# For primes q = 7 mod 8, K = Q(sqrt(-q)), p | 2 split.  Find n = order of [p] in Cl(K)
# (least n with x^2 + q y^2 = 2^(n+2), y odd... y != 0), check n >= log2(q+1)-2,
# then compute psi(p) = n-th root of eps(beta)*beta and the minimal polynomial of
# a_2 = gamma + 2/gamma over Q for each of the n choices of root (exact, sympy).
import sympy as sp
from math import log2, isqrt
def order2(q):
    k = 1
    while True:
        N = 2**(k+2)
        for y in range(1, isqrt(N//q)+1):
            x2 = N - q*y*y
            x = isqrt(x2)
            if x*x == x2 and (x - y) % 2 == 0 and not (x % 2 == 0 and y % 2 == 0 and False):
                # need gamma=(x+y sqrt(-q))/2 not divisible by 2: x,y odd
                if x % 2 == 1:
                    return k, x, y
        k += 1
s = sp.Symbol('s'); X = sp.Symbol('X')
for q in [p for p in sp.primerange(8, 400) if p % 8 == 7]:
    n, x, y = order2(q)
    h = sp.ntheory.residue_ntheory  # placeholder
    # class number via reduced forms count
    D = -q; hh = 0
    for a in range(1, isqrt(q//3)+2):
        for b in range(-a+1, a+1):
            if (b*b - D) % (4*a) == 0:
                c = (b*b - D)//(4*a)
                if c >= a and not (b < 0 and (a == c)) and sp.gcd(sp.gcd(a, abs(b)), c) == 1:
                    hh += 1
    assert n >= log2(q+1) - 2
    # eps(beta), beta=(x+y sqrt(-q))/2 == x/2 mod sqrt(-q)
    r = (x * pow(2, -1, q)) % q
    eps = sp.legendre_symbol(r, q)
    beta = (x + y*sp.sqrt(-q))/2
    # gamma^n = eps*beta ; a2 = gamma + 2/gamma = gamma + conj(gamma); min poly of a2
    g = sp.Symbol('g')
    # resultant elimination: a2 satisfies Res_g(g^n - eps*beta, g^2 - X g + 2) over K, then times conjugate
    R1 = sp.resultant(g**n - eps*beta, g**2 - X*g + 2, g)
    R2 = sp.resultant(g**n - eps*sp.conjugate(beta), g**2 - X*g + 2, g)
    P = sp.Poly(sp.expand(R1*R2), X)
    fac = sp.factor_list(P.as_expr())[1]
    degs = sorted(sp.degree(f_, X) for f_, _ in fac)
    print(q, "h=", hh, "ord[p2]=", n, "degrees of factors of poly for a_2:", degs)
