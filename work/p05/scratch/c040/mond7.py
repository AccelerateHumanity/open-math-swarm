# weak classes of generic rectangulations with N rects -> unique equal-area square dissection -> field of definition
import sys, numpy as np
from scipy.optimize import least_squares
import mpmath as mp
N=int(sys.argv[1]) if len(sys.argv)>1 else 7
mp.mp.dps=60
def tilings(W,H,N):
    g=[[0]*W for _ in range(H)]; out=[];R=[]
    def rec():
        pos=None
        for y in range(H):
            for x in range(W):
                if not g[y][x]: pos=(x,y);break
            if pos:break
        if not pos:
            if len(R)==N: out.append(list(R))
            return
        if len(R)==N:return
        x,y=pos;w=0
        while x+w<W and not g[y][x+w]:
            w+=1
            for h in range(1,H-y+1):
                for yy in range(y,y+h):
                    for xx in range(x,x+w): g[yy][xx]=1
                R.append((x,y,x+w,y+h));rec();R.pop()
                for yy in range(y,y+h):
                    for xx in range(x,x+w): g[yy][xx]=0
    rec();return out
def generic(T,W,H):
    # each interior line one connected segment, no crosses
    for c,L,M in((0,W,H),(1,H,W)):
        for l in range(1,L):
            iv=sorted({(r[1-c],r[3-c]) for r in T if r[c]==l or r[c+2]==l})
            cov=set()
            for a,b in iv: cov|=set(range(a,b))
            if not cov or max(cov)-min(cov)+1!=len(cov): return False
    cnt={}
    for r in T:
        for p in((r[0],r[1]),(r[0],r[3]),(r[2],r[1]),(r[2],r[3])): cnt[p]=cnt.get(p,0)+1
    return max(cnt.values())<4
def key(T,W,H):
    # weak class: relabel segments canonically by rect structure
    S=sorted(T,key=lambda r:(r[0]+0,r[1]))
    # canonical order: peel by reading order through adjacency (diagonal order: left-of or above transitive)
    n=len(T)
    segv=lambda x:('v',x);segh=lambda y:('h',y)
    # relation i before j if share seg i.right=j.left or i.bottom=j.top ; topological order is unique for rectangulations
    pre=[[T[i][2]==T[j][0] or T[i][3]==T[j][1] for j in range(n)] for i in range(n)]
    order=[];left=set(range(n))
    while left:
        s=[j for j in left if not any(pre[i][j] for i in left)]
        s.sort(key=lambda j:(T[j][1],-T[j][0])); # tie: any deterministic by weak structure
        amb=len(s)>1
        j=s[0];order.append(j);left.remove(j)
    ids={};k=[]
    for j in order:
        for t,v in(('v',T[j][0]),('h',T[j][1]),('v',T[j][2]),('h',T[j][3])):
            if v==0: k.append(t+'0');continue
            if (t=='v' and v==W) or (t=='h' and v==H): k.append(t+'1');continue
            ids.setdefault((t,v),len(ids));k.append(t+'_%d'%ids[t,v])
    return tuple(k)
classes={}
for W in range(1,N+1):
    H=N+1-W
    for T in tilings(W,H,N):
        if generic(T,W,H): classes.setdefault(tuple(sorted(tuple(key(T,W,H)[4*i:4*i+4]) for i in range(N))) ,(W,H,T))
print('classes',len(classes))
def solve(W,H,T):
    m=W-1+H-1
    def F(z,o=float):
        X=[o(0)]+list(z[:W-1])+[o(1)];Y=[o(0)]+list(z[W-1:])+[o(1)]
        return [N*(X[r[2]]-X[r[0]])*(Y[r[3]]-Y[r[1]])-1 for r in T][:]
    def ok(z):
        X=[0]+list(z[:W-1])+[1];Y=[0]+list(z[W-1:])+[1]
        return all(X[r[2]]-X[r[0]]>1e-9 and Y[r[3]]-Y[r[1]]>1e-9 for r in T)
    z0=[i/W for i in range(1,W)]+[i/H for i in range(1,H)]
    rng=np.random.default_rng(1)
    z=np.array(z0)
    # homotopy on areas from start layout
    a0=np.array([(r[2]-r[0])*(r[3]-r[1])/(W*H) for r in T])
    def A(z):
        X=np.r_[0,z[:W-1],1];Y=np.r_[0,z[W-1:],1]
        return np.array([(X[r[2]]-X[r[0]])*(Y[r[3]]-Y[r[1]]) for r in T])
    def J(z):
        X=np.r_[0,z[:W-1],1];Y=np.r_[0,z[W-1:],1];M=np.zeros((N,m))
        for i,r in enumerate(T):
            h=Y[r[3]]-Y[r[1]];w=X[r[2]]-X[r[0]]
            if 0<r[2]<W:M[i,r[2]-1]+=h
            if 0<r[0]<W:M[i,r[0]-1]-=h
            if 0<r[3]<H:M[i,W-1+r[3]-1]+=w
            if 0<r[1]<H:M[i,W-1+r[1]-1]-=w
        return M
    t=0;dt=.1
    while t<1:
        s=min(1,t+dt);tar=a0*(1-s)+s/N;zz=z.copy();good=False
        for it in range(12):
            d=np.linalg.lstsq(J(zz),tar-A(zz),rcond=None)[0];zz=zz+d
            if not np.all(np.isfinite(zz)):break
            if np.abs(d).max()<1e-12: good=ok(zz);break
        if good and np.abs(zz-z).max()<.1: z=zz;t=s;dt*=1.7
        else: dt/=2
        if dt<1e-7: return None
    return z,F
bad=0;res=[]
for k,(W,H,T) in classes.items():
    r=solve(W,H,T)
    if r is None: bad+=1;continue
    z=r[0]
    X=[0]+list(z[:W-1])+[1];Y=[0]+list(z[W-1:])+[1]
    D=[tuple(sorted((X[r[2]]-X[r[0]],Y[r[3]]-Y[r[1]]))) for r in T]
    D.sort();nc=min(D[i+1][0]-D[i][0] for i in range(N-1))>1e-8
    if nc: res.append((W,H,T,z))
print('unsolved',bad,'noncongruent',len(res))
for W,H,T,z in res:
    f=lambda *v:[ (lambda X,Y:[N*(X[r[2]]-X[r[0]])*(Y[r[3]]-Y[r[1]])-1 for r in T])([mp.mpf(0)]+list(v[:W-1])+[mp.mpf(1)],[mp.mpf(0)]+list(v[W-1:])+[mp.mpf(1)]) ][0][:N-1]
    s=mp.findroot(f,[mp.mpf(float(a)) for a in z],tol=1e-50)
    degs=[]
    for a in s:
        p=None
        for d in range(1,7):
            p=mp.findpoly(a,d,maxcoeff=10**6 if d<4 else 10**5,tol=1e-40)
            if p: break
        degs.append((len(p)-1,p) if p else None)
    print(W,H,T,[mp.nstr(a,8) for a in s],degs)
