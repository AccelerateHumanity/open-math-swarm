# constant for 321-avoiding permutations: Brownian motion in an A3 Weyl chamber (Karlin-McGregor, confluent)
from sympy import *
m,s,t,u=symbols('m s t u',real=True); x,y=symbols('x y',real=True)
f=exp(-(x-y)**2/2)
def e(d,X,Y): return simplify(diff(f,*d).subs({x:X,y:Y},simultaneous=True)) if d else f.subs({x:X,y:Y},simultaneous=True)
rows=[]
for X in(m,-m):
    for dx in([], [x]):
        rows.append([e(dx+dy,X,Y) for Y in(s,t) for dy in([], [y])])
D=expand(Matrix(rows).det(method='berkowitz'))
p,d=symbols('p d',real=True) # centre p, gap d>0
D2=expand(D.subs({s:p+d/2,t:p-d/2},simultaneous=True))
D2=powsimp(expand(D2))
I1=sum(integrate(simplify(a),(p,-oo,oo)) for a in Add.make_args(D2))
I1=powsimp(expand(I1)); print(I1)
import mpmath as mp
F=lambdify((m,d),I1/pi,'mpmath')
P=lambda M: mp.quad(lambda z:F(M,z),[0,2*M,2*M+3,2*M+12])
for M in(0.0001,.5,1,2,4): print(M,P(M))
print("c =",mp.quad(lambda M:1-P(M),[0,.5,1,2,4,8]))
