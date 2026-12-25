"""Independent referee checks: symbolic identities, word vs floor formula, explicit spiral in the hyperboloid model."""
import sympy as S, math
from math import isqrt
k,m,e,j,a,n,h=S.symbols('k m e j a n h')
Q=lambda x:(k-2)*(k-6)*x**2+12*(k-2)*x-4*(k-3)
s=lambda x,y:k*x-2*y
D=lambda x,y:s(x,y)**2-Q(x)
N=3+(k-2)*m-e; EN=3+(2*k-3)*m-2*e; J=k-3-a
z=lambda x:S.expand(x)==0
print('A',z(s(N,EN)-(s(m,e)+3*(k-2)+m*(k-2)*(k-6)/2+(k-6)*s(m,e)/2)))
print('B',z(D(N+j,EN+2*j)-D(m,e)-4*j*(s(m,e)+j)))
print('C',z(4*s(N+J,EN+2*J)-4-D(N+J,EN+2*J)-4*s(m+1,e+a)+4+D(m+1,e+a)))
t=S.symbols('t') # t = sigma(n)
sg=lambda x:(h-1)*(h-3)*x**2+6*(h-1)*x-2*h+3
x=(3-h)*n-3+t
d=S.expand(((h-3)*x+(6-2*h)*n-6+t)**2-sg(n-x))
print('peel identity',S.simplify(S.rem(d,t**2-sg(n),t))==0, 'Q=4sigma^2',z(Q(n)-4*sg(n).subs(h,k/2)))
def word(K,L):
    w=[0,1,2];i=0
    while len(w)<L: w+= [2]*(K-3-w[i])+[3]; i+=1
    return w[:L]
bad=0
for K in list(range(7,41))+[99,1000]:
    E=0
    for i,c in enumerate(word(K,200000),1):
        E+=c; q=(K-2)*(K-6)*i*i+12*(K-2)*i-4*(K-3)
        # floor((K i - sqrt q)/2) exactly: largest f with K i-2f >= sqrt q
        r=isqrt(q); r+= r*r<q
        if (K*i-r)//2!=E: bad+=1
print('floor mismatches',bad)
# geometry: place each new vertex by rotating the previous neighbour about v_i through 2pi/K
from mpmath import mp,mpf,cos,sin,sinh,cosh,acosh,sqrt,pi
mp.dps=60
def mk(p,q): return p[0]*q[0]+p[1]*q[1]-p[2]*q[2]
def cross(p,q): # Lorentz cross product
    return (p[1]*q[2]-p[2]*q[1],p[2]*q[0]-p[0]*q[2],-(p[0]*q[1]-p[1]*q[0]))
def rot(p,q,al): # rotate q about p on the hyperboloid
    c=-mk(p,q); u=[q[i]-c*p[i] for i in range(3)]; v=cross(p,u)
    return tuple(c*p[i]+cos(al)*u[i]+sin(al)*v[i] for i in range(3))
for K in (7,8,9,11):
    al=2*pi/K; ch=cos(al)/(1-cos(al)); d=acosh(ch)
    P=[(mpf(0),mpf(0),mpf(1)),(sinh(d),mpf(0),cosh(d))]; P.append(rot(P[0],P[1],al))
    M=300; w=word(K,M); i=0
    # orientation: v1->v2 is +al about v0; continue in + direction from v_M
    while len(P)<M:
        cur=P[-1]
        for _ in range(K-2-w[i]):
            cur=rot(P[i],cur,al); P.append(cur)
        err=max(abs(x-y) for x,y in zip(rot(P[i],cur,al),P[i+1]))
        assert err<mpf(10)**-20,(K,i,err)
        i+=1
    P=P[:M]; back=[0]*M; mn=mpf(10)**9
    for q in range(M):
        for p in range(q):
            c=-mk(P[p],P[q]); mn=min(mn,c)
            back[q]+= abs(c-ch)<mpf(10)**-15
    print(K,'min cosh - cosh d',mp.nstr(mn-ch,3),'back-degrees = word',back==w)
