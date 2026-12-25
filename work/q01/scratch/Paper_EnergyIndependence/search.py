import sys,subprocess,numpy as np,random,math
n=int(sys.argv[1]); mod=sys.argv[2] if len(sys.argv)>2 else None
def dec(s):
    b=[ord(c)-63 for c in s]; n=b[0]; bits=[(x>>(5-i))&1 for x in b[1:] for i in range(6)]
    a=[0]*n;k=0
    for j in range(1,n):
        for i in range(j):
            if bits[k]: a[i]|=1<<j;a[j]|=1<<i
            k+=1
    return n,a
from itertools import permutations
def holes(n,a):
    # odd hole >=5 detection by DFS on induced paths
    def ext(path,s,mask):
        v=path[-1]
        for u in range(s+1,n):
            if a[v]>>u&1 and not mask>>u&1:
                inn=a[u]&mask&~(1<<v)
                if inn==0: 
                    if ext(path+[u],s,mask|1<<u): return True
                elif inn==1<<s and len(path)>=4 and len(path)%2==0: return True
        return False
    return any(ext([s],s,1<<s) for s in range(n))
def imperf(n,a):
    full=(1<<n)-1
    return holes(n,a) or holes(n,[full&~a[i]&~(1<<i) for i in range(n)])
def mis(n,a):
    out=[]
    def bk(r,p,x):
        if not p and not x: out.append(r);return
        # nonadjacent cliques in complement
        q=p
        while q:
            v=(q&-q).bit_length()-1;q&=q-1
            if not p>>v&1: continue
            N=full&~a[v]&~(1<<v)
            bk(r|1<<v,p&N,x&N);p&=~(1<<v);x|=1<<v
    full=(1<<n)-1
    bk(0,full,0);return out
cmd=['nauty-geng','-cq',str(n)]+([mod] if mod else [])
best=[];cnt=0
rng=random.Random(1)
for line in subprocess.Popen(cmd,stdout=subprocess.PIPE,text=True).stdout:
    N,a=dec(line.strip())
    if len({a[i] for i in range(n)})<n: continue # twins: covered by blowup
    if not imperf(N,a): continue
    cnt+=1
    A=np.array([[a[i]>>j&1 for j in range(n)] for i in range(n)],float)
    S=np.array([[m>>i&1 for i in range(n)] for m in mis(n,a)],float)
    def f(w):
        r=np.sqrt(w); e=np.linalg.eigvalsh(A*r*r[:,None])
        return e[e>0].sum()-w.sum()+(S@w).max()
    starts=[np.ones(n)]
    for B in (8,200):
        for _ in range(3):
            starts.append(np.array([B if rng.random()<.5 else 1 for _ in range(n)],float))
    b=(9e9,None)
    for w in starts:
        c=f(w);imp=True
        while imp:
            imp=False
            for i in range(n):
                for nw in (w[i]+1,w[i]-1,w[i]*2,w[i]//2,w[i]+10,w[i]-10):
                    if 1<=nw<=1000 and nw!=w[i]:
                        z=w.copy();z[i]=nw;t=f(z)
                        if t<c-1e-9:c=t;w=z;imp=True
            # joint scaling
            for z in (np.where(w>1,w*2,1),np.where(w>1,np.maximum(1,w//2),1)):
                if z.max()<=1000:
                    t=f(z)
                    if t<c-1e-9:c=t;w=z;imp=True
        if c<b[0]:b=(c,w)
    best.append((b[0],line.strip(),b[1].astype(int).tolist(),int(A.sum()/2)))
    best.sort(key=lambda t:t[0]);best=best[:12]
print(n,mod,cnt)
for b in best: print(b)
