# Independent check: Psi by brute force from the definition, identities and coefficient bounds.
from collections import Counter
def parts(n,m=None):
    if m is None: m=n
    if n==0: yield (); return
    for a in range(min(n,m),0,-1):
        for r in parts(n-a,a): yield (a,)+r
conj=lambda l: tuple(sum(1 for x in l if x>j) for j in range(l[0])) if l else ()
def nn(l): return sum(i*x for i,x in enumerate(l))
def Psi(l):
    c=conj(l)+(0,); k=len(l)
    return k*(k-1)//2+nn(l)+sum(c[j]*c[j+1] for j in range(len(c)-1))
M=1500
s1=[0]*(M+1); s2=[0]*(M+1)
for d in range(1,M+1):
    for m in range(d,M+1,d): s1[m]+=d; s2[m]+=d*d
p=[1]+[0]*M
for d in range(1,M+1):
    for m in range(d,M+1): p[m]+=p[m-d]
c=[m*s1[m]+sum(s1[a]*s1[m-a] for a in range(1,m))+2*s1[m]-3*s2[m] for m in range(M+1)]
print("c1..9",c[1:10],"min c[5..]",min(c[5:]))
assert min(c[5:])>=0 and all(s2[m]<=2*m*m and s1[m]>=m for m in range(1,M+1))
S=lambda n: sum(c[m]*p[n-m] for m in range(1,n+1))
for n in range(1,31):
    L=list(parts(n)); assert len(L)==p[n]
    t=0;N=0
    for l in L:
        P=Psi(l); t+=P; N+=nn(l)
        if n<=20: assert 2*P==6*nn(l)+2*n-sum(v*(v+1) for v in Counter(l).values())
    assert t==3*N and 2*N==sum(s2[m]*p[n-m] for m in range(1,n+1))-n*p[n]
    d=p[n]*n*(n-1)//2-t
    assert 2*d==S(n) and (d>0)==(n>=7)
    if n<=10: print(n,p[n]*n*(n-1)//2,t,d)
for n in range(2,M+1): assert p[n]<=p[n-1]+p[n-2]
for n in range(7,M+1): assert S(n)>0
for n in range(9,M+1):
    a,b=p[n-8],p[n-9]
    assert 2*p[n-2]+4*p[n-3]+4*p[n-4]<=78*a+48*b<80*a+128*b
print("S(7),S(8)",S(7),S(8),"all ok")
