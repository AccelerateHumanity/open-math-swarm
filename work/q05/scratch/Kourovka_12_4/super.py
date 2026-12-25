# Relatively free (weak) Lie superalgebra over F3 on given generators, multilinear identity J = linearization of [x,y]^3.
# usage: super.py parities(e.g. 11 or 110) maxdeg [flag nojac3 noid]
# "weak": only multilinear super Jacobi/anticommutativity, i.e. exactly that Lambda(x)L is a Lie algebra.
import numpy as np, itertools, sys, time, random
P=3
par=[int(c) for c in sys.argv[1]]; ND=int(sys.argv[2]); noid='noid' in sys.argv; g=len(par)
class Ech:
    def __init__(s,N): s.N=N; s.r={}
    def add(s,v):
        v=v%P
        for c in np.nonzero(v)[0]:
            if v[c] and c in s.r: v=(v-v[c]*s.r[c])%P
        nz=np.nonzero(v)[0]
        if not len(nz): return False
        c=nz[0]; v=(v*v[c])%P   # inverse in F3 is itself
        for k in s.r:
            if s.r[k][c]: s.r[k]=(s.r[k]-s.r[k][c]*v)%P
        s.r[c]=v; return True
D={1:g}; Par={1:list(par)}; MD={1:[tuple(int(i==j) for j in range(g)) for i in range(g)]}
pre={} # pre[n][k]=(v index in deg n-1, gen)
T={}   # T[i,j]: array (Di,Dj,D_{i+j})
def sg(a,b): return -1 if a&b else 1
def br(i,u,j,v):
    return np.einsum('a,b,abc->c',u,v,T[i,j])%P if (i,j) in T else None
def step(n):
    d=D[n-1]; N=d*g
    # raw brackets into W=L_{n-1} (x) X
    raw={}
    raw[n-1,1]=np.zeros((d,g,N),dtype=np.int64)
    for a in range(d):
        for x in range(g): raw[n-1,1][a,x,a*g+x]=1
    if n==2: pass
    rel=[]
    for j in range(2,n):
        i=n-j; M=np.zeros((D[i],D[j],N),dtype=np.int64)
        def viaJ(u,v,x): # [u,[v,x]]=[[u,v],x]-(-1)^{|v||x|}[[u,x],v], deg u=i, deg v=j-1
            A=T[i,j-1][u,v]      # in L_{n-1}
            r=np.tensordot(A,raw[n-1,1][:,x],(0,0))
            B=T[i,1][u,x]        # in L_{i+1}
            r=r-sg(Par[j-1][v],par[x])*np.tensordot(B,raw[i+1,j-1][:,v],(0,0))
            return r%P
        for k,(v,x) in enumerate(pre[j]):
            for u in range(D[i]): M[u,k]=viaJ(u,v,x)
        raw[i,j]=M
        for v in range(D[j-1]):
            for x in range(g):
                if (v,x) in pre[j]: continue
                w=T[j-1,1][v,x]
                for u in range(D[i]):
                    rel.append((viaJ(u,v,x)-np.tensordot(w,M[u],(0,0)))%P)
    for i in range(1,n):
        j=n-i
        if i<=j:
            for u in range(D[i]):
                for v in range(D[j]):
                    rel.append((raw[i,j][u,v]+sg(Par[i][u],Par[j][v])*raw[j,i][v,u])%P)
    E=Ech(N)
    for r in rel: E.add(r)
    if n>=6 and not noid:
        # J with last bracket raw
        seen=0
        def idel(xs,ys):
            deg=lambda e:e[0]; p=lambda e:Par[e[0]][e[1]]
            tot=np.zeros(N,dtype=np.int64)
            seq0=[xs[0],xs[1],xs[2],ys[0],ys[1],ys[2]]; ps=[p(e) for e in seq0]
            for s in itertools.permutations(range(3)):
                for t in ((0,1,2),(0,2,1)):
                    order=[s[0],3+t[0],s[1],3+t[1],s[2],3+t[2]]
                    sign=1
                    for a in range(6):
                        for b in range(a+1,6):
                            if order[a]>order[b] and ps[order[a]] and ps[order[b]]: sign=-sign
                    e=[seq0[o] for o in order]
                    c=[]
                    for q in range(3):
                        A,B=e[2*q],e[2*q+1]; c.append((A[0]+B[0],T[A[0],B[0]][A[1],B[1]]))
                    q=(c[0][0]+c[1][0], br(c[0][0],c[0][1],c[1][0],c[1][1]))
                    if not q[1].any(): continue
                    tot+=sign*np.einsum('a,b,abc->c',q[1],c[2][1],raw[q[0],c[2][0]])
            return tot%P
        for degs in itertools.product(range(1,n-4),repeat=6):
            if sum(degs)!=n: continue
            if not(degs[0]<=degs[1]<=degs[2] and degs[3]<=degs[4]<=degs[5]): continue
            pools=[[(d_,k) for k in range(D[d_])] for d_ in degs]
            for tup in itertools.product(*pools):
                if not(tup[0]<=tup[1]<=tup[2] and tup[3]<=tup[4]<=tup[5]): continue
                if tup[:3]>tup[3:]: continue
                E.add(idel(tup[:3],tup[3:]))
    free=[c for c in range(N) if c not in E.r]
    D[n]=len(free); pre[n]=[(c//g,c%g) for c in free]
    Q=np.zeros((N,len(free)),dtype=np.int64)
    for k,c in enumerate(free): Q[c,k]=1
    for c,v in E.r.items(): Q[c]=(-v[free])%P
    Par[n]=[(Par[n-1][a]+par[x])%2 for a,x in pre[n]]
    MD[n]=[tuple(MD[n-1][a][q]+(q==x) for q in range(g)) for a,x in pre[n]]
    for k in raw: T[k]=(raw[k]@Q)%P
def derived(n):
    # dims of derived series by degree
    cur={i:np.eye(D[i],dtype=np.int64) for i in range(1,n+1)}; out=[]
    while any(len(v) for v in cur.values()):
        out.append([len(cur[i]) for i in range(1,n+1)]); nw={}
        for k in range(1,n+1):
            E=Ech(D[k])
            for i in range(1,k):
                j=k-i
                if i<=j and len(cur[i]) and len(cur[j]):
                    for v in np.einsum('ua,vb,abc->uvc',cur[i],cur[j],T[i,j]).reshape(-1,D[k]): E.add(v)
            nw[k]=np.array(list(E.r.values())) if E.r else np.zeros((0,D[k]),dtype=np.int64)
        cur=nw
    return out
for n in range(2,ND+1):
    t=time.time(); step(n); print(n,D[n],round(time.time()-t,1),flush=True)
    if D[n]==0: break
for r in derived(n): print(r)
