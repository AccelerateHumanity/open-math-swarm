# phi_{mP} from lattice-point counts (counts*.txt produced by count.cpp); p,q from the paper.
import sympy as sp
t=sp.symbols('t')
def load(f): return [tuple(map(int,l.split()))[1:] for l in open(f)]
def phi(seq,p,q,K):   # seq: list of (tot,fix) for kP, k=0..; numerator series truncated at degree K
    E=sum(seq[k][0]*t**k for k in range(K+1)); F=sum(seq[k][1]*t**k for k in range(K+1))
    a=sp.Poly(sp.expand(E*(1-t)**(p+q)),t).all_coeffs()[::-1][:K+1]
    b=sp.Poly(sp.expand(F*(1-t)**p*(1+t)**q),t).all_coeffs()[::-1][:K+1]
    a+= [0]*(K+1-len(a)); b+=[0]*(K+1-len(b))
    return [((x+y)//2,(x-y)//2) if (x+y)%2==0 else ('odd',x,y) for x,y in zip(a,b)]
def extrap(seq,p,kmax):  # fit identity count by degree-6 poly, fixed count by period-2 quasi-poly degree p-1, verify, extend
    k=sp.symbols('k'); n=len(seq)
    P=sp.interpolate([(i,seq[i][0]) for i in range(8)],k)
    assert all(P.subs(k,i)==seq[i][0] for i in range(n))
    Qe=sp.interpolate([(i,seq[i][1]) for i in range(0,2*p+2,2)],k); Qo=sp.interpolate([(i,seq[i][1]) for i in range(1,2*p+3,2)],k)
    assert all((Qe if i%2==0 else Qo).subs(k,i)==seq[i][1] for i in range(n))
    return [(int(P.subs(k,i)),int((Qe if i%2==0 else Qo).subs(k,i))) for i in range(kmax+1)],sp.factor(Qe-Qo)
for nm,p,q in (('5.6',4,3),('5.7',5,2)):
    s=load('counts%s.txt'%nm)
    print(nm,'phi_P (from counts, coeffs deg 0..8, chi0,chi1):',phi(s,p,q,8))
    s3=[s[3*k] for k in range(8)]
    print(nm,'phi_3P DIRECT counts deg0..7:',phi(s3,p,q,7))
    S,diff=extrap(s,p,11*9); print(nm,'Neven-Nodd =',diff)
    for m in (3,5,7,9,11):
        sm=[S[m*k] for k in range(9)]; print(nm,'phi_%dP (extrapolated quasi-poly):'%m,phi(sm,p,q,8))
