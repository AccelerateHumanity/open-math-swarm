import sympy as sp, itertools as I, random
x,y=sp.symbols('x y')
def dimD(m,n):
    a,b,c,d=m
    F=sp.symbols(f'f0:{n+1}'); G=sp.symbols(f'g0:{n+1}')
    f=sum(F[i]*x**i*y**(n-i) for i in range(n+1)); g=sum(G[i]*x**i*y**(n-i) for i in range(n+1))
    eqs=[]
    P=sp.Poly(f,x,y); eqs+= [P.coeff_monomial(x**i*y**(n-i)) for i in range(min(a,n+1))]
    P=sp.Poly(g,x,y); eqs+= [P.coeff_monomial(y**i*x**(n-i)) for i in range(min(b,n+1))]
    for al,mu in ((1,c),(-1,d)):  # alpha = x - al*y ; theta(alpha)= f - al g ; substitute x = al*y + z
        z=sp.symbols('z'); h=sp.expand((f-al*g).subs(x,al*y+z)); P=sp.Poly(h,z,y)
        eqs+=[P.coeff_monomial(z**i*y**(n-i)) for i in range(min(mu,n+1))]
    M=sp.Matrix([[sp.diff(e,v) for v in F+G] for e in eqs])
    return 2*(n+1)-M.rank()
def delta(m):
    s=sum(m)//2; return 2*dimD(m,s-1)
for m in [(2,2,3,1),(3,3,3,3),(3,1,2,2),(2,3,2,1),(4,4,5,3),(4,3,4,5),(5,3,7,9),(3,7,5,9),(6,3,8,3)]:
    print(m,sum(m),delta(m) if sum(m)%2==0 else None)
