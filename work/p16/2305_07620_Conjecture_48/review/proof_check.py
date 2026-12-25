# Independent recomputation (own code): cyclotomics by exact division of q^n-1.
from sympy import symbols, Poly, isprime, totient
def mul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r
def div(a,b): # monic b
    a=a[:]; q=[0]*(len(a)-len(b)+1)
    for i in range(len(q)-1,-1,-1):
        q[i]=a[i+len(b)-1]
        for j,y in enumerate(b): a[i+j]-=q[i]*y
    assert not any(a); return q
def rem(a,b):
    a=a[:]
    for i in range(len(a)-len(b),-1,-1):
        c=a[i+len(b)-1]
        for j,y in enumerate(b): a[i+j]-=c*y
    return any(a)
def phi(n,m={}):
    if n not in m:
        p=[-1]+[0]*(n-1)+[1]
        for d in range(1,n):
            if n%d==0: p=div(p,phi(d))
        m[n]=p
    return m[n]
def prod(e):
    f=[1]
    for n,k in e.items():
        for _ in range(k): f=mul(f,phi(n))
    return f
def uni(f):
    m=f.index(max(f)); return all(x<=y for x,y in zip(f[:m],f[1:m+1])) and all(x>=y for x,y in zip(f[m:],f[m+1:]))
print("Phi4,9,10,30",phi(4),phi(9),phi(10),phi(30))
q=symbols('q')
for e in ({4:8,9:7,30:2},{4:3,8:2,9:3,25:1,30:1},{4:5,8:1,9:3,25:1,30:1},{4:8,9:5,20:1,30:1},{4:32,9:28,30:8}):
    f=prod(e); d=len(f)-1
    divs=[n for n in range(1,6*d) if totient(n)<=d and not rem(f,phi(n))] if d<100 else None
    lc=all(f[i]**2>=f[i-1]*f[i+1] for i in range(1,d))
    print(e,"deg",d,"pal",f==f[::-1],"min",min(f),"unimodal",uni(f),"strict up to middle",all(f[i]<f[i+1] for i in range(d//2)),"logconcave",lc,"f(1)",sum(f),"cyclotomic divisors",divs)
    if d<100: print("  ",f[:d//2+1]); assert not any(isprime(n) for n in divs)
f=prod({4:8,9:7,30:2})
print("sympy factorisation:",[(g.as_expr(),k) for g,k in Poly(f[::-1],q).factor_list()[1]])
