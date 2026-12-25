from trans2 import *
from collections import Counter
for p1 in (6,12):
    al=cells(28,0,0,p1,0)
    for k in range(3):
        c=Counter((r,c,s)[k] for (r,c),(d,s) in al.items()); print(p1,'rcs'[k],[c[i] for i in range(28)])
    # bulk symbols at m=3
    for m in (1,3): print(sorted((r+c+delta(28,m,r,c))%(28+4*m) for r,c in bulk(28,0,0,m,p1,0)),sorted(c for r,c in bulk(28,0,0,m,p1,0)))
    for r in (0,1,13,14,15,27): print(r,[(c,al[r,c][1]) for c in range(28) if (r,c) in al])
