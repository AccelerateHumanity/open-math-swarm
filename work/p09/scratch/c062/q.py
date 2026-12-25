from fractions import Fraction
exec(open('canon.py').read().split("def sfrac")[0].replace("N=int(sys.argv[1]); M=int(sys.argv[2])",""))
import sympy
q=[Q(k) for k in range(30)]
print(q[:26])
for s in (0,1):
  for n in range(1,15):
    d=sympy.Matrix(n,n,lambda i,j:q[i+j+s]).det(method='bareiss'); print(s,n,d>0, end=' ')
  print()
