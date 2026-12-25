from anti import *
for p in (0.7071,0.70710678):
    V=np.array([(1,0,0),(0,1,0),(-1,0,0),(0,-1,0),(p,p,1),(-p,p,1),(-p,-p,1),(p,-p,1)],float)
    d=dist(V,150,2); print(p,d[0],d[2][:6])
