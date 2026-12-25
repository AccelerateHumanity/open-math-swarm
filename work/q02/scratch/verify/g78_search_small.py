# independent random search: A=union of tubes {g: angle(g p,q)<s} and balls; exact product membership re-derived; quaternion Haar sampling
import numpy as np,time,sys
from scipy.spatial.transform import Rotation as Ro
rng=np.random.default_rng(int(sys.argv[1])); T0=time.time()
an=lambda x:np.arccos(np.clip(x,-1,1))
def un(): v=rng.normal(size=3); return v/np.linalg.norm(v)
def val(sh,G):
    A=np.zeros(len(G),bool); P=A.copy()
    tr=np.einsum
    for i,(t,x,y,s) in enumerate(sh):
        A|= an(G@x@y)<s if t else an((tr('nij,ij->n',G,x)-1)/2)<s
        for (t2,x2,y2,s2) in sh:
            S=s+s2
            if t and t2: P|=abs(an(G@x2@y)-an(x@y2))<S
            elif t: P|=an(G@(x2.T@x)@y)<S
            elif t2: P|=an(G@x2@(x@y2))<S
            else: P|=an((tr('nij,ij->n',G,x@x2)-1)/2)<S
    m=A.mean(); return m,P.mean()
def new():
    if rng.random()<.6:
        p=un(); return (1,p,p if rng.random()<.5 else un(),rng.uniform(.05,1.2))
    return (0,Ro.random(random_state=int(rng.integers(1<<30))).as_matrix(),None,rng.uniform(.2,1.3))
def mv(o,e):
    R=lambda:Ro.from_rotvec(rng.normal(size=3)*e).as_matrix()
    return (o[0],R()@o[1],None if o[2] is None else R()@o[2],abs(o[3]+e*rng.normal()))
rat=lambda r:r[1]/(4*r[0]*(1-r[0])) if .03<r[0]<.3 else 9
G=Ro.random(5000,random_state=1).as_matrix(); H=Ro.random(300000,random_state=2).as_matrix(); out=[]
while time.time()-T0<float(sys.argv[2]):
    A=[new() for _ in range(rng.integers(2,6))]; f=rat(val(A,G))
    for it in range(300):
        B=list(A); i=rng.integers(len(A)); B[i]=mv(A[i],.3*.985**it+.01)
        g=rat(val(B,G))
        if g<=f:A,f=B,g
    r=val(A,H); q=np.array([0.,0.])
    if rat(r)<1.004:
        for _ in range(40): q+=np.array(val(A,Ro.random(250000,random_state=int(rng.integers(1<<30))).as_matrix()))/40
        x=[[an(o[1]@o[2]) if o[0] else an((np.trace(o[1])-1)/2)] for o in A]; print("RECHECK 1e7 samples: small-sample",rat(r),"large-sample",q[1]/(4*q[0]*(1-q[0])),"mu",q[0],[(o[0],round(o[3],4)) for o in A],np.round(np.ravel(x),3),flush=True)
    out.append((rat(r),r[0],[(o[0],round(o[3],2)) for o in A]))
out.sort(key=lambda z:z[0]); print(len(out)); [print(o) for o in out[:6]]
