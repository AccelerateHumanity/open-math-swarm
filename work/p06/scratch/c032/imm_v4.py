# independent check in 4 variables: hook Schur polys by bialternant, Imm_(2,1) of Giambelli matrix of (3,3,3,3)
import sympy as sp, itertools
X=sp.symbols('x1:5'); N=4
den=sp.Matrix(N,N,lambda i,j: X[j]**(N-1-i)).det()
def schur(part):
    part=list(part)+[0]*(N-len(part))
    if len(part)>N: return sp.Integer(0)
    num=sp.Matrix(N,N,lambda i,j: X[j]**(part[i]+N-1-i)).det()
    q,r=sp.div(sp.Poly(num,*X),sp.Poly(den,*X)); assert r.is_zero
    return q.as_expr()
lam=(3,3,3,3); al=[2,1,0]; be=[3,2,1]
H=[[sp.expand(schur((al[i]+1,)+(1,)*be[j])) for j in range(3)] for i in range(3)]
chi={(1,1,1):2,(2,1):0,(3,):-1}
def ct(p):
    seen=set();c=[]
    for i in range(3):
        if i in seen: continue
        l=0;j=i
        while j not in seen: seen.add(j);j=p[j];l+=1
        c.append(l)
    return tuple(sorted(c,reverse=True))
F=sp.expand(sum(chi[ct(p)]*H[0][p[0]]*H[1][p[1]]*H[2][p[2]] for p in itertools.permutations(range(3))))
P=sp.Poly(F,*X)
for e in [(6,3,2,1),(5,4,2,1),(5,3,3,1),(5,3,2,2),(4,4,3,1),(4,4,2,2),(4,3,3,2),(3,3,3,3),(6,2,2,2),(7,2,2,1)]:
    print(e,P.coeff_monomial(sp.prod([X[i]**e[i] for i in range(4)])))
print("negative coeffs:",[c for c in P.coeffs() if c<0][:5])
