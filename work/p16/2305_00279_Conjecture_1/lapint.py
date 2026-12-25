"""Connected graphs with connected complement, <= half of all edges, integral Laplacian, on n vertices."""
import numpy as np, subprocess, sys
n=int(sys.argv[1]); pairs=[(i,j) for j in range(1,n) for i in range(j)]; m=len(pairs)
I=np.array([p[0] for p in pairs]); J=np.array([p[1] for p in pairs]); tot=0
p=subprocess.Popen(["nauty-geng","-cq",str(n),f"0:{m//2}"],stdout=subprocess.PIPE)
nb=(m+5)//6
def batch(lines):
    a=np.frombuffer(b"".join(lines),dtype=np.uint8).reshape(len(lines),nb+2)[:,1:1+nb]-63
    b=np.unpackbits(a[:,:,None],axis=2)[:,:,2:].reshape(len(lines),-1)[:,:m].astype(float)
    L=np.zeros((len(lines),n,n)); L[:,I,J]=-b; L[:,J,I]=-b
    ix=np.arange(n); L[:,ix,ix]=-L.sum(2)
    w=np.linalg.eigvalsh(L); good=(np.abs(w-np.round(w)).max(1)<1e-7)&(w[:,1]>.5)&(w[:,-1]<n-.5)
    for k in np.nonzero(good)[0]: print(lines[k].decode().strip(),*np.round(w[k]).astype(int),flush=True)
buf=[]
for l in p.stdout:
    buf.append(l); tot+=1
    if len(buf)==20000: batch(buf); buf=[]
if buf: batch(buf)
print("#total",tot)
