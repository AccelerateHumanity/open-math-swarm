import pickle,sys,numpy as np
from search import *
np.set_printoptions(precision=4,suppress=True,linewidth=170)
d=pickle.load(open(sys.argv[1],'rb')); k=sys.argv[2]; k=int(k) if k.isdigit() else k
f,(Q,e,x,y)=d[k]; a=np.cumsum(x*x);b=np.cumsum(y*y); Z=(Q*e)@Q.conj().T
print(f,'normal defect',np.abs(Z@Z.conj().T-Z.conj().T@Z).max(),np.abs(Z).max())
A,B=np.diag(a/a[-1]),np.diag(b/b[-1]); Z=Z/np.linalg.norm(Z@A@B,2)
print('ratio',np.linalg.norm(A@Z@B,2)/np.linalg.norm(Z@A@B,2)); print('a',np.diag(A));print('b',np.diag(B));print('eig',e/abs(e).max(),abs(e)/abs(e).max())
print('sv AZB',np.linalg.svd(A@Z@B)[1],'ZAB',np.linalg.svd(Z@A@B)[1]);print(np.abs(Z));print(Z)
