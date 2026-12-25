"""Exact integer verification of the 6-point certificate.
Usage: verify6.py make  (rounds the floating solution to an integer factor, writes cert6.npz)
       verify6.py       (checks cert6.npz; every step in int64 with an overflow guard)
Bound proved: p* >= min_H ( d(H) - sum_b <Q_b, C_b(H)> ), Q_b = L_b L_b^T / 4^S, 24*C integer up to the factor below."""
import numpy as np,sys
from fractions import Fraction as Fr
tmp='/root/lab/tmp/';S=15
sizes=[int(l.split()[1]) for l in open(tmp+'meta6x.txt')];off=np.cumsum([0]+[s*s for s in sizes])
if sys.argv[1:]==['make']:
    Q=np.load(tmp+'Q6x.npy');out={}
    for b,s in enumerate(sizes):
        q=Q[off[b]:off[b+1]].reshape(s,s);q=np.triu(q)+np.triu(q,1).T
        w,V=np.linalg.eigh(q);k=w>1e-7;out[f'L{b}']=np.rint(V[:,k]*np.sqrt(w[k])*2**S).astype(np.int32);print(b,s,k.sum(),w.min(),w.max())
    np.savez_compressed('cert6.npz',**out)
H=np.fromfile(tmp+'H6x.bin',dtype=np.uint64);K=len(H)
rec=np.fromfile(tmp+'rec6x.bin',dtype=np.dtype([('h','<i4'),('b','<i4'),('i','<i4'),('j','<i4'),('w','<f8')]))
Z=np.load('cert6.npz');Q=[]
for b,s in enumerate(sizes):
    L=Z[f'L{b}'].astype(np.int64);assert L.shape[0]==s and float(np.abs(L).max())**2*L.shape[1]<2**62;Q.append((L@L.T).ravel())
Q=np.concatenate(Q)
# off-diagonal stored entries are half weights, counted twice; 48*mult is an integer
m=np.where(rec['i']==rec['j'],1.,2.)*rec['w']*48;mi=np.rint(m).astype(np.int64);assert np.abs(m-mi).max()<1e-6
lin=off[rec['b']]+rec['i'].astype(np.int64)*np.array(sizes)[rec['b']]+rec['j']
q=Q[lin];assert float(np.abs(q).max())*float(mi.max())*5000<2**62 and np.bincount(rec['h']).max()<5000
val=np.zeros(K,dtype=np.int64);np.add.at(val,rec['h'],mi*q)
ob=np.zeros(K,dtype=np.int64)
for t in range(20): ob+=((H>>np.uint64(2*t))&np.uint64(3))!=0
best=min((Fr(int(n),20)-Fr(int(v.max()),48*4**S)) for n in np.unique(ob) for v in [val[ob==n]])
print('certified lower bound',best,float(best))
