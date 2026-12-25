"""Exact check of the counterexample: lists all double normals of T and the value of the frame b, c, b x c."""
from fractions import Fraction as F
from search import analyse, dot, cross, grads
V=[(0,0,0),(2,2,1),(0,-1,-1),(1,0,0)]
u=grads(V); c,p,t=analyse(V)
print("gradients",[tuple(map(str,x)) for x in u])
for x in c: print("double normal", x[0],x[1],tuple(map(str,x[3])))
print("orthogonal pairs",p,"orthogonal triples",t)
def psi(e):
    pv=[dot(v,e) for v in V]; q=[dot(x,e) for x in u]
    return F(max(pv)-min(pv))*sum(abs(x) for x in q)/2/dot(e,e)
b=(0,2,-3); d=(2,3,2)
fr=[b,d,cross(b,d)]
print("frame",fr,[str(psi(e)) for e in fr],"sum",sum(psi(e) for e in fr))
