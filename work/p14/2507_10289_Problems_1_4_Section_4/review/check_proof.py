"""Independent exact recheck of the algebra and the first-order descriptions used in the proof."""
from fractions import Fraction as Q
import itertools, random
import sympy as sp
R=sp.Rational; Mx=sp.Matrix; I2=sp.eye(2)
# products
def T(a): return sp.diag(a,1)
B=Mx([[R(5,4),R(3,4)],[R(3,4),R(5,4)]]); b=R(-17,25)
J=sp.diag(1,-1); assert B.T*J*B==J
assert B*B*T(b)*B==Mx([[R(-2,5),R(63,50)],[0,R(17,10)]])
assert B*T(b)*B*B==Mx([[R(-2,5),0],[R(63,50),R(17,10)]])
E=Mx([[R(3,5),R(-4,5)],[R(4,5),R(3,5)]]); c=R(7,18)
assert E.T*E==I2
assert E*E*T(c)*E==Mx([[R(-5,6),R(-22,45)],[0,R(-7,15)]])
assert E.T*T(c)*E.T*E.T==Mx([[R(-5,6),0],[R(-22,45),R(-7,15)]])
# symbolic identities
x,y,z,t,a,u,v=sp.symbols('x y z t a u v')
z0=sp.zeros(2)
U=Mx([[x,y],[0,z]]); al=1+t*z/y
assert sp.simplify(Mx([[1,t],[0,1]])*U*T(al)-T(al)*U)==z0
L=Mx([[x,0],[y,z]]); al=y/(y-t*x)
assert sp.simplify(Mx([[1,0],[t,1]])*T(al)*L-L*T(al))==z0
W=Mx([[1,1],[0,1]])*Mx([[1,0],[-1,1]])*Mx([[1,1],[0,1]])
assert W==Mx([[0,1],[-1,0]]) and T(-1)*W*T(-a)*W==sp.diag(1,a)
def el(i,j,c): m=sp.eye(3); m[i,j]=c; return m
assert el(1,0,-t)*el(0,2,-1)*el(1,0,t)*el(0,2,1)==el(1,2,t)
print("matrix identities ok")
# geometry in Q^d, exact, small grid: the seven conditions of Par  <=>  a!=b, noncollinear, e=b+c-a
def sub(p,q): return tuple(i-j for i,j in zip(p,q))
def rank(vs):
    return sp.Matrix(vs).rank()
def solve2(p,u,q,w):
    """is there s,r with p+s u = q+r w (u,w nonzero)?"""
    A=[u,tuple(-k for k in w)]
    return rank([*A,sub(q,p)])==rank(A)
def Ln(a,b,z): return a!=b and rank([sub(b,a),sub(z,a)])==1
def meet(a,b,c,e): return a!=b and c!=e and solve2(a,sub(b,a),c,sub(e,c))
def Par(a,b,c,e):
    return a!=b and not Ln(a,b,c) and c!=e and b!=e and not meet(a,b,c,e) and not meet(a,c,b,e) and meet(a,e,b,c)
def Par2(a,b,c,e): return a!=b and not Ln(a,b,c) and e==tuple(p+q-r for p,q,r in zip(b,c,a))
pts=list(itertools.product(range(-1,3),repeat=2)); n=k=0
o=(0,0)
for bb in pts:
  for cc in pts:
    for ee in pts:
      p=Par(o,bb,cc,ee); assert p==Par2(o,bb,cc,ee); n+=1; k+=p
random.seed(1)
for _ in range(3000):
    f=lambda: tuple(random.randint(-1,1) for _ in range(3))
    aa,bb,cc=f(),f(),f(); ee=f() if random.random()<.6 else tuple(p+q-r for p,q,r in zip(bb,cc,aa))
    p=Par(aa,bb,cc,ee); assert p==Par2(aa,bb,cc,ee); n+=1; k+=p
print("Par description ok on",n,"quadruples,",k,"parallelograms")
# relations preserved (exact, random points, d=2,3,4), including negative/irrational-free a
def app(m,i,p): p=list(p); p0,pi=p[0],p[i]; p[0]=m[0][0]*p0+m[0][1]*pi; p[i]=m[1][0]*p0+m[1][1]*pi; return tuple(p)
sq=lambda p,q: sum((r-s)**2 for r,s in zip(p,q))
light=lambda p,q: (p[0]-q[0])**2==sum((r-s)**2 for r,s in zip(p[1:],q[1:]))
congS=lambda p,q,r,s: sq(p,q)==sq(r,s) and p[0]==q[0] and r[0]==s[0]
rest=lambda p,q:p[1:]==q[1:]
BB=[[Q(5,4),Q(3,4)],[Q(3,4),Q(5,4)]]; EE=[[Q(3,5),Q(-4,5)],[Q(4,5),Q(3,5)]]
hit=[0]*4
for d in (2,3,4):
  for _ in range(20000):
    P=[tuple(random.randint(0,2) for _ in range(d)) for _ in range(4)]
    i=random.randrange(1,d); s=random.choice([Q(-17,25),Q(7,18),Q(-3),Q(2)])
    A=[app([[s,0],[0,1]],i,p) for p in P]; L1=[app(BB,i,p) for p in P]; E1=[app(EE,i,p) for p in P]
    assert light(*P[:2])==light(*L1[:2]); assert (sq(*P[:2])==sq(*P[2:]))==(sq(*E1[:2])==sq(*E1[2:]))
    assert congS(*P)==congS(*A) and rest(*P[:2])==rest(*A[:2])
    hit[0]+=light(*P[:2]);hit[1]+=sq(*P[:2])==sq(*P[2:]);hit[2]+=congS(*P);hit[3]+=rest(*P[:2])
print("relations respected; positive cases light/cong/congS/rest:",hit)
