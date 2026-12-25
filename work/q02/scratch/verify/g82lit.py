from sympy import *
t=symbols('t');r=lambda a,b:list(range(a,b+1))
S=[[0],[0,1],[-1,1,4],[-1,1,2,3],[-2,-1,1,2,3],[-1,0,1,3,4,7],r(-3,-1)+r(1,4),r(-3,-1)+r(1,5),[-2,-1,1,2,5,6,7,10,11],r(-3,-1)+r(1,7),[-5,-3,-1,0,1,3,5,7,8,10,12],r(-5,-1)+r(1,7),r(-3,-1)+r(1,5)+r(9,13)]
for n,A in enumerate(S,1):
    assert len(set(A))==n
    p=Poly(sum(chebyshevt(abs(a),t) for a in A),t)
    if p.degree()<=0: print(n,0);continue
    m=int(p.eval(-1)==0); c=p.count_roots(-1,1)
    print(n,2*(c-m)+m)
