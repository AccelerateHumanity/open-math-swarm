import sympy as s
x,y,z=v=s.symbols('x y z')
F=s.Matrix([(1+x*y)**3*z+y**2*(1+x*y)*(4+3*x*y), y+3*x*(1+x*y)**2*z+3*x*y**2*(4+3*x*y), 2*x-3*x**2*y-x**3*z])
print("det",s.expand(F.jacobian(v).det()))
R=s.Rational
for p in [(0,0,R(-1,4)),(1,R(-3,2),R(13,2)),(-1,R(3,2),R(13,2))]: print(p,list(F.subs(dict(zip(v,p)),simultaneous=True)))
