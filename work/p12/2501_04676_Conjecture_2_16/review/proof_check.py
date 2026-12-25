"""Independent exact check of the counterexample (exponents of e kept as integers)."""
from fractions import Fraction as F
N=80
def a(n): return 1 if n<0 else -1            # A(n)=e^{a(n)} I
def phi(k,n):                                 # exponent of Phi(k,n), from the product / inverse product
    return sum(a(j) for j in range(n,k)) if k>=n else -sum(a(j) for j in range(k,n))
sgn=lambda n:(n>0)-(n<0)
tight=0
for n in range(-N,N+1):
    for k in range(-N,N+1):
        e=phi(k,n); assert e==abs(n)-abs(k)
        bound=(-(k-n) if k>=n else (k-n))+2*sgn(n)*n
        if k>=n: assert e<=-(k-n)+2*sgn(n)*n
        if k<=n: assert e<=(k-n)+2*sgn(n)*n
        tight+= e==bound
mul=lambda X,Y:[[sum(X[i][t]*Y[t][j] for t in range(2)) for j in range(2)] for i in range(2)]
P=[[1,0],[0,0]];Q=[[1,0],[1,0]]
assert mul(P,P)==P and mul(Q,Q)==Q and mul(P,Q)==P and mul(Q,P)==Q and P!=Q
def det(u,v): return u[0]*v[1]-u[1]*v[0]
kerP=kerQ=(0,1); imP=(1,0); imQ=(1,1)
ap=lambda M,v:tuple(M[i][0]*v[0]+M[i][1]*v[1] for i in range(2))
assert ap(P,kerP)==(0,0)==ap(Q,kerQ) and ap(P,imP)==imP and ap(Q,imQ)==imQ
assert det(imP,kerQ)!=0 and det(imQ,kerP)!=0
# paper's printed variant: switch at n=-1 (A=e for n<-1, e^-1 for n>=-1): deviation from |n|-|k| bounded
def a2(n): return 1 if n<-1 else -1
def phi2(k,n): return sum(a2(j) for j in range(n,k)) if k>=n else -sum(a2(j) for j in range(k,n))
print("max |deviation| for switch at -1:",max(abs(phi2(k,n)-abs(n)+abs(k)) for n in range(-N,N+1) for k in range(-N,N+1)))
print("all checks passed; equality cases:",tight)
