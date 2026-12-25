import sys,time;from cert import *;from scipy.spatial import ConvexHull
s=2**-.5;h=3.6
w=np.array([(1,0,1),(0,1,1),(-1,0,1),(0,-1,1),(s,s,-1),(-s,s,-1),(-s,-s,-1),(s,-s,-1),(0,0,h),(0,0,-h)]);w[:,2]/=2
H=ConvexHull(w);F=np.c_[H.equations[:,:3],-H.equations[:,3]];T=[np.r_[[[0,0,0]],w[t]] for t in H.simplices]
import cert
VOL=6*H.volume
MT=max(abs(np.linalg.det(np.c_[w[list(q)],np.ones(4)])) for q in itertools.combinations(range(10),4))
_m=sys.argv[4] if len(sys.argv)>4 else '0'
cert.D0={'0':0,'v':VOL/27,'t':MT/27}[_m]
print(VOL,MT)
def longest(p):
    return max(((np.linalg.norm(p[a]-p[b]),a,b) for a in range(4) for b in range(a)))
def split(P,i):
    _,a,b=longest(P[i]);m=(P[i][a]+P[i][b])/2;o=[]
    for z in(a,b):
        Q=P.copy();Q[i]=P[i].copy();Q[i][z]=m;o.append(Q)
    return o
def tree(P,mode,limit=400,e=None):
    if e is None:e=lp(P,F)[0]
    st=[(P,e,0)];leaves=0;md=0;nl=1
    while st:
        P,e,dp=st.pop();md=max(md,dp)
        if e>1e-4:leaves+=1;continue
        if leaves+len(st)>limit:return None,md,nl
        if mode==0:
            i=max(range(4),key=lambda i:longest(P[i])[0]);ch=[(Q,lp(Q,F)[0]) for Q in split(P,i)];nl+=2
        else:
            best=None
            for i in range(4):
                c=[(Q,lp(Q,F)[0]) for Q in split(P,i)];nl+=2
                key=(sum(min(x[1],1e-3) for x in c))
                if best is None or key>best[0]:best=(key,c)
            ch=best[1]
        st+=[(Q,x,dp+1) for Q,x in ch]
    return leaves,md,nl
if __name__=='__main__':
    rng=np.random.default_rng(int(sys.argv[1]));mode=int(sys.argv[2]);t0=time.time()
    while time.time()-t0<float(sys.argv[3]):
        ix=rng.integers(16,size=4);print(ix,tree(np.array([T[i] for i in ix]),mode),round(time.time()-t0),flush=True)
