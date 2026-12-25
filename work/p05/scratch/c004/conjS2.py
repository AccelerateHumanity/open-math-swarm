# reads res2 output (blocks: header then " H^n dim d: A ...") and tests Conjecture S for all simple F_p C_r-modules S, G = P x| C_r
import sys,re
import numpy as np
def nullity(M,p):
    M=M.copy()%p;n,m=M.shape;r=0
    for c in range(m):
        piv=None
        for i in range(r,n):
            if M[i,c]:piv=i;break
        if piv is None:continue
        M[[r,piv]]=M[[piv,r]];M[r]=M[r]*pow(int(M[r,c]),p-2,p)%p
        for i in range(n):
            if i!=r and M[i,c]:M[i]=(M[i]-M[i,c]*M[r])%p
        r+=1
        if r==n:break
    return m-r
def mpow(M,e,p):
    R=np.eye(len(M),dtype=np.int64);B=M%p
    while e:
        if e&1:R=R@B%p
        B=B@B%p;e>>=1
    return R
def polymulmod(a,b,p):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]=(c[i+j]+x*y)%p
    return c
def factors_xr1(r,p):
    # irreducible factors of x^r-1 over F_p via cyclotomic orbits: return minimal polys of zeta^a ; build companion matrix over F_p by brute force using F_p[x]/(x^r-1) action on orbit-subspace
    # simple modules = F_p C_r e_O ; realize S as subspace of regular rep: kernel of f(s) for f irreducible. Simpler: find all irreducible factors by Berlekamp-free brute force for small degree
    import itertools
    def pmod(a,m):
        a=a[:]
        while len(a)>=len(m) and any(a):
            if a[-1]==0:a.pop();continue
            c=a[-1]*pow(m[-1],p-2,p)%p;sh=len(a)-len(m)
            for i,x in enumerate(m):a[sh+i]=(a[sh+i]-c*x)%p
            a.pop()
        while a and a[-1]==0:a.pop()
        return a
    f=[p-1]+[0]*(r-1)+[1];res=[]
    d=1
    while len(f)>1:
        found=False
        for coeffs in itertools.product(range(p),repeat=d):
            g=list(coeffs)+[1]
            if not pmod(f,g):
                # divide
                q=[];a=f[:]
                while len(a)>=len(g):
                    c=a[-1];sh=len(a)-len(g);q.append(c)
                    for i,x in enumerate(g):a[sh+i]=(a[sh+i]-c*x)%p
                    a.pop()
                f=q[::-1];res.append(g);found=True;break
        if not found:d+=1
    return res
def companion(g,p):
    d=len(g)-1;M=np.zeros((d,d),dtype=np.int64)
    for i in range(d-1):M[i+1,i]=1
    for i in range(d):M[i,d-1]=(-g[i])%p
    return M
blocks=[];cur=None
for line in open(sys.argv[1]):
    if line.startswith('p='):
        m=re.match(r'p=(\d+) \|P\|=(\d+) #(\d+) r=(\d+)',line);cur=dict(p=int(m[1]),N=int(m[2]),id=int(m[3]),r=int(m[4]),H=[]);blocks.append(cur)
    elif ' H^' in line:
        d=int(re.search(r'dim (\d+)',line)[1]);vals=list(map(int,line.split(' A')[1].split())) if ' A' in line else []
        cur['H'].append(np.array(vals,dtype=np.int64).reshape(d,d) if d else np.zeros((0,0),dtype=np.int64))
for b in blocks:
    p,r=b['p'],b['r'];fs=factors_xr1(r,p);out=[]
    for g in fs:
        M=companion(g,p);d=len(M);Mi=np.round(np.linalg.inv(M)*1).astype(np.int64) if False else None
        # inverse mod p
        Minv=mpow(M,r-1,p);assert (M@Minv%p==np.eye(d)).all()
        C=np.kron(M,Minv.T)%p   # X -> M X M^-1 on vec
        ext=[]
        assert all((mpow(A,r,p)==np.eye(len(A))).all() for A in b['H'] if len(A))
        for A in b['H']:
            if A.shape[0]==0:ext.append(0);continue
            T=np.kron(A,C)%p;T=(T-np.eye(T.shape[0],dtype=np.int64))%p;ext.append(nullity(T,p))
        if ext and ext[0]>0 and 0 in ext:out.append((g,ext))
        if ext and ext[0]>0 and 0 in ext: print("!!! COUNTEREXAMPLE?",b['p'],b['N'],b['id'],r,g,ext,flush=True)
    print(b['p'],b['N'],b['id'],'r',r,'simples',len(fs),'checked degrees',len(b['H']),flush=True)
