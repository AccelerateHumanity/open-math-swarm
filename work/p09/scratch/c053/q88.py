# phi_{mP} (m odd) from phi_P: rows (value at 1, value at sigma); Clarke Examples 5.6, 5.7
import numpy as np
def dil(h,g,p,q,m):
    J=[1]*m; S=[(-1)**j for j in range(m)]
    a,b=np.array(h,object),np.array(g,object)
    for _ in range(p+q): a=np.convolve(a,J)
    for _ in range(p): b=np.convolve(b,J)
    for _ in range(q): b=np.convolve(b,S)
    return a[::m],b[::m]
for nm,x0,x1,p,q in [('5.6',[1,0,1,0,1],[0,1,-1,1,0],4,3),('5.7',[1,0,1,1],[0,1,-1,1],5,2)]:
    h=[a+b for a,b in zip(x0,x1)]; g=[a-b for a,b in zip(x0,x1)]
    for m in (1,3,5,7):
        a,b=dil(h,g,p,q,m); print(nm,m,[((x+y)//2,(x-y)//2) for x,y in zip(a,b)])
