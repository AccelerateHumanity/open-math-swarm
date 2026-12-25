from fractions import Fraction as Fr
from scipy.spatial import ConvexHull
import numpy as np
P=7071
V=[(10000,0,-5000),(0,10000,-5000),(-10000,0,-5000),(0,-10000,-5000),(P,P,5000),(-P,P,5000),(-P,-P,5000),(P,-P,5000)]
h=ConvexHull(np.array(V,float)); c=[Fr(sum(v[m] for v in V),8) for m in range(3)]
def det3(a,b,c_): return a[0]*(b[1]*c_[2]-b[2]*c_[1])-a[1]*(b[0]*c_[2]-b[2]*c_[0])+a[2]*(b[0]*c_[1]-b[1]*c_[0])
vol6=0
for s in h.simplices:
    a,b,d=[[Fr(V[i][m])-c[m] for m in range(3)] for i in s]
    vol6+=abs(det3(a,b,d))
print("6vol",vol6, float(vol6), "Dmin=6vol/27", float(vol6/27))
