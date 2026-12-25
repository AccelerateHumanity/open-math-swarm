from anti import *
V=anti(1); V=V-V.mean(0)
d=dist(V,200,1); print(d[0]); T=d[1]; print(np.round(T,5))
r,L,W=ratio(T,V); print(np.round(L,4))
from scipy.spatial import ConvexHull
H=setup(V)
for p in T: print('slack',np.round(np.sort(-(H[:,:3]@p+H[:,3]))[:4],5))
