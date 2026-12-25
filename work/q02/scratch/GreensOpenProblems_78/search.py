# A = union of rotation balls B(g,r) and tubes T(p,q,s)={g: angle(gp,q)<s}.
# Products are exact:  B(g,r)B(h,t)=B(gh,r+t);  B(g,r)T(p,q,s)=T(p,gq,s+r);
# T(p,q,s)B(g,r)=T(g^-1 p,q,s+r);  T(p1,q1,s1)T(p2,q2,s2)={g: |angle(g p2,q1)-angle(p1,q2)|<s1+s2}.
# Hill climbing on ratio mu(A^2)/min(1,4mu(1-mu)), mu by Monte Carlo.
import numpy as np,time,sys
rng=np.random.default_rng(int(sys.argv[1])); T0=time.time(); LIM=float(sys.argv[2])
def Q(n):
    q=rng.normal(size=(n,4)); q/=np.linalg.norm(q,axis=1)[:,None]; w,x,y,z=q.T
    return np.array([[1-2*(y*y+z*z),2*(x*y-z*w),2*(x*z+y*w)],[2*(x*y+z*w),1-2*(x*x+z*z),2*(y*z-x*w)],[2*(x*z-y*w),2*(y*z+x*w),1-2*(x*x+y*y)]]).transpose(2,0,1)
def small(e):
    v=rng.normal(size=3)*e; t=np.linalg.norm(v); k=v/t; K=np.array([[0,-k[2],k[1]],[k[2],0,-k[0]],[-k[1],k[0],0]])
    return np.eye(3)+np.sin(t)*K+(1-np.cos(t))*K@K
ac=lambda x:np.arccos(np.clip(x,-1,1))
def unit(): v=rng.normal(size=3); return v/np.linalg.norm(v)
def member(G,o):
    if o[0]=='B': return ac((np.einsum('nij,ij->n',G,o[1])-1)/2)<o[2]
    if o[0]=='T': return ac((G@o[1])@o[2])<o[3]
    return abs(ac((G@o[1])@o[2])-o[3])<o[4]
def prod(a,b):
    if a[0]=='B' and b[0]=='B': return('B',a[1]@b[1],a[2]+b[2])
    if a[0]=='B': return('T',b[1],a[1]@b[2],b[3]+a[2])
    if b[0]=='B': return('T',b[1].T@a[1],a[2],a[3]+b[2])
    return('R',b[1],a[2],ac(a[1]@b[2]),a[3]+b[3])
def ev(A,G):
    m=np.zeros(len(G),bool); p=m.copy()
    for a in A: m|=member(G,a)
    for a in A:
        for b in A: p|=member(G,prod(a,b))
    u=m.mean(); return u,p.mean(),(p.mean()/min(1,4*u*(1-u)) if .03<u<.5 else 9)
def rnd():
    if rng.random()<.4: return('B',Q(1)[0],rng.uniform(.3,1.5))
    return('T',unit(),unit(),rng.uniform(.1,1.2))
def mut(o,e):
    if o[0]=='B': return('B',small(e)@o[1],abs(o[2]+e*rng.normal()))
    return('T',small(e)@o[1],small(e)@o[2],abs(o[3]+e*rng.normal()))
G=Q(6000); H=Q(300000); best=[]
while time.time()-T0<LIM:
    k=rng.integers(1,6); A=[rnd() for _ in range(k)]
    if rng.random()<.3:
        u=unit(); A[0]=('T',u,u,rng.uniform(.3,1.4))
    r=ev(A,G)
    for it in range(500):
        e=.4*.99**it+.01; B=list(A); i=rng.integers(k); B[i]=mut(B[i],e)
        s=ev(B,G)
        if s[2]<=r[2]: A,r=B,s
    f=ev(A,H); best.append((f[2],f[0],f[1],[(o[0],round(float(o[-1]),2)) for o in A]))
best.sort(key=lambda x:x[0]); print(len(best),'runs')
for b in best[:8]: print(b)
