# cutting-plane CSDP for the N=6 flag SDP with optimality conditions at lambda fixed
import numpy as np, subprocess, time, os, sys, scipy.sparse as sp
import argparse; ap=argparse.ArgumentParser(); ap.add_argument('--lam',type=float,default=4/9); ap.add_argument('--opt',type=int,default=1); ap.add_argument('--start',type=int,default=2000); ap.add_argument('--add',type=int,default=600); ap.add_argument('--rounds',type=int,default=10); ap.add_argument('--blocks',default='all'); ap.add_argument('--tag',default='r'); ap.add_argument('--cap',type=float,default=2000.); ap.add_argument('--delta',type=float,default=.1); a=ap.parse_args()
W='/root/lab/tmp/A/'; D=W+a.tag+'/'; os.makedirs(D,exist_ok=True)
ld=lambda n: np.fromfile(W+'q_'+n,dtype=np.int32).reshape(-1,5)
meta=dict(tuple(map(int,l.split())) for l in open(W+'q_meta')); ob=np.load(W+'ob6.npy'); N=len(ob); lam=a.lam
blk=[b for b in meta if b<100 and (a.blocks=='all' or str(b) in a.blocks.split(','))]+([100,101,102] if a.opt else [])
nx=meta[200] if a.opt else 0
SC=10.
def csr(R,n,m=1.): # rows -> sparse per class vector over (block,i,j)
    R=R[np.isin(R[:,1],blk)]; return R[:,0],off_of(R),R[:,4]*m
bi={b:k for k,b in enumerate(blk)}; sz=[meta[b] for b in blk]; off=np.cumsum([0]+[x*x for x in sz]); lut=np.full(300,-1); 
for b in blk: lut[b]=bi[b]
def off_of(R): k=lut[R[:,1]]; return off[k]+R[:,2].astype(np.int64)*np.array(sz)[k]+R[:,3]
# entry value v at (i<=j) is the total for the unordered pair; matrix entry = v/2 off-diagonal
S=ld('S'); r,c,v=csr(S,720); M=sp.csr_matrix((v*SC/720,(r,c)),shape=(N,off[-1])); del S
if a.opt:
    for nm,f in (('D',1.),('O',-lam)):
        r,c,v=csr(ld(nm),720); M=M+sp.csr_matrix((v*f*SC/720,(r,c)),shape=(N,off[-1]))
    X=ld('X'); FX=np.zeros((N,nx)); np.add.at(FX,(X[:,0],X[:,2]),X[:,4]*np.where(X[:,3]==0,1.,-lam)*SC/720)
    B=ld('B'); g5=B[:,0].max()+1; B1=B[B[:,1]<200]; r,c,v=csr(B1,120); MB=sp.csr_matrix((v*SC/120,(r,c)),shape=(g5,off[-1])).tocsr(); B2=B[B[:,1]==200]; FB=np.zeros((g5,nx)); np.add.at(FB,(B2[:,0],B2[:,2]),B2[:,4]*SC/120)
else: g5=0
print('blocks',dict(zip(blk,sz)),'nnz/row',M.nnz/N,flush=True)
sl=np.load(W+'slack6.npy'); af=D+'act.npy'
act=set(np.load(af).tolist()) if os.path.exists(af) else set(np.argsort(sl,kind='stable')[:a.start].tolist())|set(np.argsort(ob,kind='stable')[:300].tolist())
nb=len(blk); szs=np.array(sz)
def lines(Mr,q0):
    Mr=Mr.tocoo(); k=np.searchsorted(off,Mr.col,side='right')-1; rel=Mr.col-off[k]; i=rel//szs[k]; j=rel%szs[k]; v=np.where(i==j,Mr.data,Mr.data/2)
    o=np.argsort(Mr.row,kind='stable'); return [(q0+x,b+1,p+1,q+1,w) for x,b,p,q,w in zip(Mr.row[o].tolist(),k[o].tolist(),i[o].tolist(),j[o].tolist(),v[o].tolist())]
for rd in range(a.rounds):
    t0=time.time(); A=np.array(sorted(act)); n=len(A); m=n+g5+1; L=nb+1
    # LP block: 1..n slack, n+1 s+, n+2 s-, next g5 bracket slack, 2nx c+-, cap slack
    nl=n+2+g5+2*nx+1; rhs=np.r_[ob[A]-lam,np.full(g5,1-a.delta),a.cap]
    with open(D+'p.dat-s','w') as f:
        f.write(f"{m}\n{L}\n{' '.join(map(str,sz))} -{nl}\n{' '.join(map(repr,rhs.tolist()))}\n0 {L} {n+1} {n+1} 1.0\n0 {L} {n+2} {n+2} -1.0\n")
        f.write(''.join('%d %d %d %d %.17g\n'%t for t in lines(M[A],1)))
        for q in range(n): f.write(f"{q+1} {L} {q+1} {q+1} 1.0\n{q+1} {L} {n+1} {n+1} 1.0\n{q+1} {L} {n+2} {n+2} -1.0\n")
        if a.opt:
            f.write(''.join('%d %d %d %d %.17g\n'%t for t in lines(MB,n+1)))
            for q in range(g5): f.write(f"{n+1+q} {L} {n+3+q} {n+3+q} 1.0\n")
            for Fm,q0 in ((FX[A],1),(FB,n+1)):
                for q,x in zip(*np.nonzero(Fm)):
                    e=n+3+g5+x; w=float(Fm[q,x]); f.write(f"{q0+q} {L} {e} {e} {w!r}\n{q0+q} {L} {e+nx} {e+nx} {-w!r}\n")
        for b,s in enumerate(sz): f.write(''.join(f"{m} {b+1} {i+1} {i+1} 1.0\n" for i in range(s)))
        for e in range(n+3+g5,nl+1): f.write(f"{m} {L} {e} {e} 1.0\n")
    open(D+'param.csdp','w').write("axtol=1.0e-7\natytol=1.0e-7\nobjtol=1.0e-6\npinftol=1.0e8\ndinftol=1.0e8\nmaxiter=60\nminstepfrac=0.90\nmaxstepfrac=0.97\nminstepp=1.0e-8\nminstepd=1.0e-8\nusexzgap=1\ntweakgap=0\naffine=0\nprintlevel=1\nperturbobj=1\nfastmode=0\n")
    o=subprocess.run(['csdp','p.dat-s','p.sol'],cwd=D,capture_output=True,text=True,env={**os.environ,'OPENBLAS_NUM_THREADS':'2'}).stdout; open(D+'log','w').write(o)
    q=np.zeros(off[-1]); lp=np.zeros(nl+1)
    with open(D+'p.sol') as f:
        y=np.array(f.readline().split(),float)
        for l in f:
            if l[0]!='2': continue
            _,b,i,j,v=l.split(); b=int(b)-1;i=int(i);j=int(j)
            if b<nb: q[off[b]+(i-1)*sz[b]+j-1]=float(v)
            else: lp[i]=float(v)
    s=lp[n+1]-lp[n+2]; val=ob-lam-M@q
    if a.opt: cc=lp[n+3+g5:n+3+g5+nx]-lp[n+3+g5+nx:n+3+g5+2*nx]; val-=FX@cc; np.save(D+'c.npy',cc)
    viol=np.nonzero(val<s-1e-6)[0]
    print(rd,'act',n,'s',round(s,7),'=> bound if feasible',round(lam+s,6),'true min',round(val.min(),6),'viol',len(viol),'capslack',round(lp[nl],1),'t',round(time.time()-t0),o.splitlines()[0:0],[x for x in o.splitlines() if 'uccess' in x or 'artial' in x or 'tuck' in x],flush=True)
    np.save(D+'q.npy',q); np.save(D+'y.npy',y); np.save(D+'A.npy',A); np.save(D+'val.npy',val)
    if len(viol)==0: break
    act=set(A[(val[A]-s)<3e-2].tolist())|set(viol[np.argsort(val[viol])][:a.add].tolist()); np.save(af,np.array(sorted(act)))
