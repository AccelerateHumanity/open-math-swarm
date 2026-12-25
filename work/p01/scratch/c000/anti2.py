from anti import *
import subprocess
V=anti(1); print('climb check',subprocess.run(['/root/lab/tmp/d3','8','1','1','0'],input=' '.join(map(str,V.ravel())),text=True,capture_output=True).stdout,flush=True)
d=dist(V,900,5); print('%.10f'%d[0],d[2][:5],np.unique(np.round(d[2],5))[:8]); print(d[1],flush=True)
r,L,W=ratio(d[1],V-V.mean(0)); print(np.round(L,5),'s',-L.min(axis=1),flush=True)
for tw in (.7,.75): print('tw',tw,dist(anti(1,tw),50)[0],flush=True)
for r in (.98,): print('r',r,dist(anti(r),50)[0],flush=True)
for k in (5,6,7): print('k',k,dist(anti(1,np.pi/k,k),50)[0],flush=True)
# 4D trials
a=np.pi/4
def orb(p): return np.array(p)
t=2*np.pi*np.arange(8)/8
for q in (2,3): print('4D orbit 8',q,dist(np.c_[np.cos(t),np.sin(t),np.cos(q*t),np.sin(q*t)],40)[0],flush=True)
