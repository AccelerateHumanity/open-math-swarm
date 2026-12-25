import trans2
from trans2 import *
print(fam.CFG if 'fam' in globals() else CFG, specials(28))
for ms in([0,1,6],[0,1,2],[0,1,3],[0,1,9],[1,2,3],[0,1,2,3,9,10]):
    trans2.MS[:]=ms
    print(ms,[[ (p,a) for p in range(4,9) for a in (0,1) if isinstance(solve(n0,0,0,p,a,mi,9),list)] for n0 in (28,30) for mi in range(3)])
trans2.MS[:]=[0,1,6];x=cells(28,0,0,7,0)
trans2.MS[:]=[0,1,9];y=cells(28,0,0,7,0);print(set(x)^set(y))
