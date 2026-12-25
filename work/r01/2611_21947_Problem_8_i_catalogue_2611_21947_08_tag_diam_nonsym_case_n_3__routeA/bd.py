# cells = products of 4 boundary triangles (WLOG all v_j on bd K, by pushing); 81 vertex tuples
import sys,time,itertools,numpy as np;from scipy.optimize import linprog;from scipy.spatial import ConvexHull
TUP=np.array(list(itertools.product(range(3),repeat=4)));R81=np.arange(81)
IDX=[([a for a in range(4) if a!=i],[a for a in range(4) if a!=c],(-1)**(i+c)) for i in range(4) for c in range(4)]
class K:
    def __init__(s,w,dmode='0'):
        s.w=np.array(w,float);H=ConvexHull(s.w);s.F=np.c_[H.equations[:,:3],-H.equations[:,3]];s.S=H.simplices;s.T=[s.w[t] for t in H.simplices];s.vol=6*H.volume
        s.D0={'0':0,'v':s.vol/27,'t':max(abs(np.linalg.det(np.c_[s.w[list(q)],np.ones(4)])) for q in itertools.combinations(range(len(s.w)),4))/27}[dmode]
        F=np.unique(np.round(s.F,9),axis=0);s.Fu=F;nf=len(F);A2=np.zeros((12*nf,37))
        for q in range(12):A2[q*nf:(q+1)*nf,q*3:q*3+3]=F[:,:3]
        s.A2=A2;s.b2=np.tile(F[:,3],12)
    def lp(s,P):
        V=np.concatenate([np.stack([P[i][TUP[:,i]] for i in range(4)],1),np.ones((81,4,1))],2);dt=np.linalg.det(V);C=np.zeros((81,4,4))
        for k,(r,c,sg) in enumerate(IDX):C[:,k//4,k%4]=sg*np.linalg.det(V[:,r][:,:,c])
        A=np.zeros((81,37));b=-2*dt-C[:,:,3].sum(1)
        for i in range(4):
            for c in range(3):A[R81,(i*3+TUP[:,i])*3+c]+=C[:,i,c]
        A[:,36]=dt-s.D0
        c=np.zeros(37);c[36]=-1
        r=linprog(c,np.r_[A,s.A2],np.r_[b,s.b2],bounds=[(None,None)]*36+[(-1,20)],method='highs')
        return (-r.fun,r.x) if r.status==0 else (-9,None)
def longest(p):return max(((np.linalg.norm(p[a]-p[b]),a,b) for a in range(3) for b in range(a)))
def split(P,i):
    _,a,b=longest(P[i]);m=(P[i][a]+P[i][b])/2;o=[]
    for z in(a,b):
        Q=P.copy();Q[i]=P[i].copy();Q[i][z]=m;o.append(Q)
    return o
def tree(B,P,limit=400):
    st=[(P,B.lp(P)[0],0)];leaves=0;md=0
    while st:
        P,e,dp=st.pop();md=max(md,dp)
        if e>1e-4:leaves+=1;continue
        if leaves+len(st)>limit:return None,md
        i=max(range(4),key=lambda i:longest(P[i])[0]);st+=[(Q,B.lp(Q)[0],dp+1) for Q in split(P,i)]
    return leaves,md
def bicap(h=3.6,a=1,b=2**-.5,c=2.):return [(a,0,1/c),(0,a,1/c),(-a,0,1/c),(0,-a,1/c),(b,b,-1/c),(-b,b,-1/c),(-b,-b,-1/c),(b,-b,-1/c),(0,0,h/c),(0,0,-h/c)]
if __name__=='__main__':
    rng=np.random.default_rng(int(sys.argv[1]));t0=time.time();B=K(bicap(*map(float,sys.argv[4:])),sys.argv[3]);res=[]
    while time.time()-t0<float(sys.argv[2]):
        ix=rng.integers(len(B.T),size=4);r=tree(B,np.array([B.T[i] for i in ix]));res.append(r[0] or 999)
    print(sys.argv[3:],len(res),'mean',np.mean(res),'frac1',np.mean(np.array(res)==1),sorted(res)[::-1][:25])
