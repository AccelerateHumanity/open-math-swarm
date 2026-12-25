import numpy as np, sys
sys.path.insert(0,'.')
from modules import run
from algs import witt, sub, gl
def cross(p):
    C=np.zeros((3,3,3),dtype=np.int64)
    for (i,j,k) in [(0,1,2),(1,2,0),(2,0,1)]:
        C[i,j,k]=1; C[j,i,k]=(-1)%p
    return C
def sl(p,n):
    C=gl(p,n); d=n*n; eye=np.eye(d,dtype=np.int64)
    basis=[eye[i*n+j] for i in range(n) for j in range(n) if i!=j]+[eye[i*n+i]-eye[(i+1)*n+i+1] for i in range(n-1)]
    return sub(C,p,basis)
if __name__=="__main__":
  which=sys.argv[1]; md=int(sys.argv[2])
  if which=='K2': run('cross_F2',cross(2),2,md)
  if which=='sl3': run('sl3_F2',sl(2,3),2,md)
  if which=='p3':
    run('sl2_F3',sl(3,2),3,md); run('W11_F3',witt(3,1),3,md); run('gl2_F3',gl(3,2),3,md)
  if which=='KK':
    C=cross(2); D=np.zeros((6,6,6),dtype=np.int64); D[:3,:3,:3]=C; D[3:,3:,3:]=C; run('KxK_F2',D,2,md)
