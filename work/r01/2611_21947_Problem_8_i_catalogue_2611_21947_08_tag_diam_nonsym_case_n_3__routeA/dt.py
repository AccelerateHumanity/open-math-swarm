import ctypes,numpy as np,os
from scipy.spatial import ConvexHull
H=os.path.dirname(os.path.abspath(__file__))
so=os.path.join(os.environ.get('RA_TMP',H),'dt.so')
if not os.path.exists(so) or os.path.getmtime(so)<os.path.getmtime(H+'/dt.cpp'):
    os.system(f'g++ -O3 -march=native -shared -fPIC -o {so} {H}/dt.cpp')
_l=ctypes.CDLL(so);_l.dsimp.restype=ctypes.c_double
P=np.ctypeslib.ndpointer(dtype=np.float64,flags='C')
_l.dsimp.argtypes=[ctypes.c_int,ctypes.c_int,P,ctypes.c_int,P,ctypes.c_int,ctypes.c_uint,P,P,ctypes.c_void_p]
def hull(w):
    h=ConvexHull(w);w=w[h.vertices];e=h.equations
    e=np.unique(np.round(e,10),axis=0);return w,np.c_[e[:,:-1],-e[:,-1]]
def d(w,starts=60,seed=0,full=False):
    w=np.array(w,float);w=w-w.mean(0);w=w/np.sqrt((w**2).sum(1).max());w,f=hull(w);w=np.ascontiguousarray(w);f=np.ascontiguousarray(f);n=w.shape[1]
    bv=np.zeros((n+1,n));vals=np.zeros(starts);al=np.zeros((starts,n+1,n)) if full else None
    b=_l.dsimp(n,len(w),w,len(f),f,starts,seed,bv,vals,al.ctypes.data if full else None)
    return (b,bv,vals,al,w,f) if full else b
