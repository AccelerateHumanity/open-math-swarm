from anti import *
A=anti(1);A=A-A.mean(0);o=np.zeros((8,1))
print('bipyramid',dist(np.r_[np.c_[A,o],[[0,0,0,1],[0,0,0,-1]]],40)[0],flush=True)
print('prism',dist(np.r_[np.c_[A,o],np.c_[A,o+1]],25)[0],flush=True)
S=np.array([[1,0],[0,1],[-1,0],[0,-1]]);c=2**-.5;R=S@np.array([[c,c],[-c,c]])
# 4D analogue: cube x{0} and rotated octahedra-like tops
Q=np.array([(a,b,d) for a in(1,-1) for b in(1,-1) for d in(1,-1)])/3**.5; O=np.r_[np.eye(3),-np.eye(3)]
print('cube/octa layers',dist(np.r_[np.c_[Q,np.zeros(8)],np.c_[O,np.ones(6)]],40)[0],flush=True)
print('octa/octa rotated',dist(np.r_[np.c_[O,np.zeros(6)],np.c_[O@np.array([[c,c,0],[-c,c,0],[0,0,1]]),np.ones(6)]],40)[0],flush=True)
