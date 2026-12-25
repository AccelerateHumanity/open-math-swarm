import sympy as sp, random
from math import prod
x=sp.symbols('x')
print(sp.expand((1+x)*(1+x**2)*(1-x**2-x**4)-(1+x**2+(1+x)*(x**2+2*x**6))))
def Sp_(n,q): return q**(n*n)*prod(q**(2*i)-1 for i in range(1,n+1))
def GL(n,q): return prod(q**n-q**i for i in range(n))
def Op(k,q): return 2*q**(k*(k-1))*(q**k-1)*prod(q**(2*i)-1 for i in range(1,k))
def cnt(n,q):
    P=Sp_(n,q)//(2*GL(n,q))+sum(Sp_(n,q)//(Sp_(k,q)*Sp_(n-k,q)) for k in range(1,n))//2
    O=sum(Sp_(n,q)//(Op(k,q)*Sp_(n-k,q)) for k in range(1,n+1))
    return P,O,Sp_(n,q)//(2*GL(n,q))
print(cnt(3,5))
print(all(cnt(n,q)[2]>cnt(n,q)[1] for n in range(3,15) for q in (5,9,13,17,25,29,37,41,49,81,125)))
# explicit element of order 130 in PSp(6,5) and random orders in Omega(7,5) (products of two reflections of equal norm class)
p=5
def mul(A,B): return tuple(tuple(sum(a*b for a,b in zip(r,c))%p for c in zip(*B)) for r in A)
def I(n): return tuple(tuple(int(i==j) for j in range(n)) for i in range(n))
def neg(A): return tuple(tuple(-a%p for a in r) for r in A)
def order(A,proj,lim=400):
    e=I(len(A)); B=A
    for k in range(1,lim):
        if B==e or (proj and B==neg(e)): return k
        B=mul(B,A)
    return None
def tv(n,J,v,c): # transvection w->w+c B(w,v)v
    Jv=[sum(J[i][j]*v[j] for j in range(n)) for i in range(n)]
    return tuple(tuple((int(i==j)+c*v[i]*Jv[j])%p for j in range(n)) for i in range(n))
random.seed(1)
def J(n): 
    h=n//2; return [[(1 if j==i+h else -1 if i==j+h else 0) for j in range(n)] for i in range(n)]
def rv(n):
    while 1:
        v=[random.randrange(p) for _ in range(n)]
        if any(v): return v
mx=0
for _ in range(3000):
    A=I(6)
    for _ in range(8): A=mul(A,tv(6,J(6),rv(6),random.randrange(1,5)))
    mx=max(mx,order(A,True))
print("PSp(6,5) random max projective order",mx)
def refl(v):
    q=sum(a*a for a in v)%p; c=-2*pow(q,-1,p)
    return q,tuple(tuple((int(i==j)+c*v[i]*v[j])%p for j in range(7)) for i in range(7))
os_,so=set(),set()
for _ in range(6000):
    A=I(7); s=1
    for _ in range(8):
        while 1:
            v=rv(7)
            if sum(a*a for a in v)%p: break
        q,R=refl(v); s=s*q%p; A=mul(A,R)
    (os_ if s in(1,4) else so).add(order(A,False))
print("Omega(7,5) orders",sorted(os_)); print("SO minus Omega orders",sorted(so))
