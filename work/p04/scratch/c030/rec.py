from math import factorial
import sympy as sp
N=80
f=[factorial(i) for i in range(N+2)]
S=[sum((f[n]//(f[a]*f[b]*f[n-a-b]))**3 for a in range(n+1) for b in range(n-a+1)) for n in range(N)]
n=sp.symbols('n')
for order in (2,3,4):
  for deg in range(1,7):
    unk=(order+1)*(deg+1)
    if unk+5>N-order: break
    rows=[]
    for m in range(order,N):
        rows.append([sp.Integer(m)**e*S[m-j] for j in range(order+1) for e in range(deg+1)])
    Mx=sp.Matrix(rows)
    ns=Mx.nullspace()
    if ns:
        v=ns[0]; v=v*sp.lcm([x.q for x in v])
        polys=[sum(v[j*(deg+1)+e]*n**e for e in range(deg+1)) for j in range(order+1)]
        print("order",order,"deg",deg,[sp.factor(p) for p in polys]); break
  else: continue
  break
