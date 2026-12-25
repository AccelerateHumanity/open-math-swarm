# Independent recheck (integer arithmetic, no use of the author's scripts).
def row(n,m):
    b=[1]
    for k in range(1,n+1): b.append(b[-1]*(n+k)//k)
    return [x**m for x in b]
def D(n,m):
    a,b,c=row(n-1,m),row(n,m),row(n+1,m)
    r=[0]*(2*n+1)
    for i,x in enumerate(a):
        for j,y in enumerate(c): r[i+j]+=x*y
    for i,x in enumerate(b):
        for j,y in enumerate(b): r[i+j]-=x*y
    return r
f=lambda m:276**m+325**m-2*300**m+575**m-576**m
B=lambda m:576**m-575**m
A=lambda m:276**m+325**m-2*300**m
for m in range(2,41):
    assert D(23,m)[2]==f(m)
    assert (f(m)<0)==(m>=4)
assert f(4)==-2999950
d=D(23,4); print("n=23,m=4 negative coeffs:",[(j,x) for j,x in enumerate(d) if x<0])
print("rows",[row(r,4)[:3] for r in (22,23,24)])
print("base m=5:",251*B(5)-50*300**5, A(5)-B(5), "(a) at m=4:",251*B(4)-50*300**4)
for m in range(5,400):
    assert 50*300**m<=251*B(m) and A(m)<B(m)
    assert B(m+1)==576*B(m)+575**m and A(m+1)==325*A(m)-49*276**m+50*300**m
print("first failing n:",{m:next(n for n in range(1,60) if min(D(n,m))<0) for m in range(4,13)})
print("m=2,3 failures n<=60:",[(m,n) for m in (2,3) for n in range(1,61) if min(D(n,m))<0])
c=lambda n,m:(n*(n+1)//2)**m+((n+2)*(n+3)//2)**m-2*((n+1)*(n+2)//2)**m+((n+1)**2-1)**m-(n+1)**(2*m)
for n in range(3,60): 
    assert all(c(n,m)==D(n,m)[2] for m in range(2,8)); assert (c(n,4)<0)==(n>=23)
# polynomial identity of degree <=8 in t: 20 points suffice
for t in range(20): assert 8*c(23+t,4)==-(4*t**6+492*t**5+24272*t**4+601932*t**3+7562500*t**2+39939984*t+23999600)
print("all assertions passed")
