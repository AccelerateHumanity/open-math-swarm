"""Check the example of Conj 6.5 (2607.18746) and the operator identity that carries Lemma 6.2 over to beta."""
from sympy import symbols, cancel, expand, Poly
b,*x=symbols('b x1 x2 x3 x4')
def sw(f,i): return f.xreplace({x[i]:x[i+1],x[i+1]:x[i]})
def d(f,i): return expand(cancel((f-sw(f,i))/(x[i]-x[i+1])))
def dg(f,i): return d(expand((1+b*x[i+1])*f),i)
def pi(f,i): return d(expand(x[i]*(1+b*x[i+1])*f),i)
def mon(a):
    r=1
    for v,e in zip(x,a): r*=v**e
    return r
def las(a):
    a=list(a)
    for i in range(len(a)-1):
        if a[i]<a[i+1]:
            c=a[:];c[i],c[i+1]=c[i+1],c[i]
            return pi(las(c),i)
    return mon(a)
def groth(code):
    c=list(code)
    for i in range(len(c)-1):
        if c[i]<=c[i+1]:          # ascent at i: w s_i has code (c[i+1]+1,c[i])
            e=c[:]; e[i],e[i+1]=c[i+1]+1,c[i]
            return dg(groth(e),i)
    return mon(c)
for N in (2,3,4):
    print(N, expand(groth((N,0,N))-las((N,0,N))-las((N+1,0,N-1))-b*las((N+1,0,N)))==0)
f=x[0]**3*x[2]+b*x[1]; g=x[0]**2+x[1]*x[2]
F=lambda f:pi(f,0)
print('commutation',expand(g*F(f)-F(expand(sw(g,0)*f))-expand(d(g,0)*x[0]*(1+b*x[1])*f))==0,'idempotent',expand(F(F(f))-F(f))==0)
