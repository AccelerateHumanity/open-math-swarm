# Independent exact check: K_{2,3}, R as sum of pairwise effective resistances (paper Def. 4.2),
# compared with n*sum 1/lambda_j (paper identity (1)); no numerics.
from sympy import *
from itertools import combinations
def L(a,b):
    M=zeros(5)
    for u,w in((0,a),(1,b)):
        for v in(2,3,4):
            M[u,u]+=w;M[v,v]+=w;M[u,v]-=w;M[v,u]-=w
    return M
def r(M,i,j):  # det(L minus rows/cols i,j)/det(L minus i)
    A=M.copy();A.row_del(j);A.col_del(j);A.row_del(i);A.col_del(i)
    B=M.copy();B.row_del(i);B.col_del(i)
    return A.det()/B.det()
t=Rational(739,5865)
for a,b in((1,1),(5,12),(5*t,12*t)):
    M=L(a,b);x=symbols('x')
    ev=sorted(e for e,m in roots(M.charpoly(x).as_expr(),x).items() for _ in range(m))
    R1=5*sum(1/e for e in ev[1:]);R2=sum(r(M,i,j) for i,j in combinations(range(5),2))
    print((a,b),ev,"R_spec",R1,"R_pairs",R2,"l2*R",ev[1]*R1); assert R1==R2
