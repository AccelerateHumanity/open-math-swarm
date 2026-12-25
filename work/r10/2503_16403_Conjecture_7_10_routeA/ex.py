from fast import *
from sympy import factorint
def fs(x):
    if x==0: return '0'
    return ('-' if x<0 else '')+'*'.join(f'{p}^{e}' for p,e in sorted({**factorint(abs(x).numerator),**{p:-e for p,e in factorint(x.denominator).items()}}.items()))
for m in (0,1,2):
  for j in range(2,6):
    for n in (7,8):
      print(m,j,n,'q',[str(q(j,n,b,m)) for b in range(0,n)])
      print('   dq',[fs(q(j,n,b,m)-q(j,n,b+1,m)) for b in range(0,n)])
