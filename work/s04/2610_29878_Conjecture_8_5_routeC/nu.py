import sys; from griess import *
import flint
def nu(G,kap):
    C,B=G.algebra(kap); d=len(B)
    q=lambda x: flint.fmpq(x.numerator,x.denominator)
    Bi=flint.fmpq_mat(d,d,[q(x) for r in B for x in r]).inv()
    Bi=[[F(int(Bi[i,j].p),int(Bi[i,j].q)) for j in range(d)] for i in range(d)]
    R=range(d)
    v=[sum(Bi[i][j]*C[i][j][l] for i in R for j in R) for l in R]
    qq=sum(v[a]*v[b]*B[a][b] for a in R for b in R)
    # sum |e_i e_j|^2 = Bi[i][i']Bi[j][j'] B(C_ij,C_i'j')
    # M_i = L_i matrix: tr(Bi..): sum_{i,i'} Bi[i,i'] tr(L_i L_i') (associative form)
    L=[[[C[i][j][l] for l in R] for j in R] for i in R]
    tt=sum(Bi[i][p]*sum(L[i][a][b]*L[p][b][a] for a in R for b in R) for i in R for p in R if Bi[i][p])
    return qq-tt, qq, tt
def ratfit(f,maxd=14):
    """interpolate rational function num/den from exact samples by linear algebra"""
    pts=[];K=[F(-n-1,1)+F(1,7) for n in range(2*maxd+8)]
    vals=[f(k) for k in K]
    for dd in range(0,maxd+1):
        nu_=2*dd+2
        rows=[[k**i for i in range(dd+1)]+[-v*k**i for i in range(dd+1)] for k,v in list(zip(K,vals))[:nu_+4]]
        N=nullspace(rows,nu_)
        if N:
            v=N[0]; x=sp.symbols('kappa')
            n=sum(sp.Rational(v[i].numerator,v[i].denominator)*x**i for i in range(dd+1))
            e=sum(sp.Rational(v[dd+1+i].numerator,v[dd+1+i].denominator)*x**i for i in range(dd+1))
            r=sp.factor(n/e)
            for k,val in zip(K,vals): assert r.subs(x,sp.Rational(k.numerator,k.denominator))==sp.Rational(val.numerator,val.denominator)
            return r
    return None
if __name__=='__main__':
    t,n,dg=sys.argv[1],int(sys.argv[2]),sys.argv[3]
    G=Griess(t,n,dg); print(t,n,dg,'dim g0',G.m,'M1',len(G.M1))
    x=sp.symbols('kappa')
    c=ratfit(lambda k:G.central(k),3); print('c=',c, 'zeros',[r.evalf(6) for r in sp.roots(sp.numer(c),x)])
    r=ratfit(lambda k:nu(G,k)[0],int(sys.argv[4]) if len(sys.argv)>4 else 14); print('nu=',r)
    if r is not None:
        for q in (sp.numer(r),sp.denom(r)): print('roots',[ (z.evalf(6)) for z in sp.Poly(q,x).nroots()])
