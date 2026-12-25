from nu import *
import sys
t,n,dg=sys.argv[1],int(sys.argv[2]),sys.argv[3]
G=Griess(t,n,dg)
for k in map(F,sys.argv[4:]):
    C,B=G.algebra(k); print('kappa',k,'c',G.central(k),float(G.central(k)))
    d=len(B); X=sp.symbols('x0:%d'%d)
    S=lambda f: sp.Rational(f.numerator,f.denominator)
    eqs=[sum(S(C[i][j][l])*X[i]*X[j] for i in range(d) for j in range(d))-2*X[l] for l in range(d)]
    sols=sp.solve_poly_system(eqs,*X) if d<=2 else None
    gb=sp.groebner(eqs,*X,order='lex')
    # central charge of idempotents
    z=sp.symbols('z'); cc=2*sum(S(B[i][j])*X[i]*X[j] for i in range(d) for j in range(d))
    gb=sp.groebner(eqs+[z-cc],*X,z,order='lex')
    p=[q for q in gb.exprs if q.free_symbols<={z}]
    print(sp.factor(p[0]),[r.evalf(8) for r in sp.Poly(p[0],z).nroots()])
