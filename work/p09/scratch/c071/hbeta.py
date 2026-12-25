# H^beta and defect (arXiv 2608.18519) for graphic matroids & direct sums, mod p.  L_a g_y = sum_{x<.y, x v a=y} g_x ; D g_y = sum m(x,y)/s(x) g_x (up to rank scalar)
import sys,random,itertools
import numpy as np, networkx as nx
P=32003
def rowspace(A):
    A=A%P; r=0; m,n=A.shape
    for c in range(n):
        nz=np.nonzero(A[r:,c])[0]
        if len(nz)==0: continue
        p=r+nz[0]
        if p!=r: A[[r,p]]=A[[p,r]]
        A[r]=A[r]*pow(int(A[r,c]),P-2,P)%P
        o=np.nonzero(A[:,c])[0]; o=o[o!=r]
        if len(o): A[o]=(A[o]-np.outer(A[o,c],A[r]))%P
        r+=1
        if r==m: break
    return A[:r]
def flats_graphic(n,E):
    # flats as closures; bitmask over E
    def closure(par):
        m=0
        for i,(u,v) in enumerate(E):
            if par[u]==par[v]: m|=1<<i
        return m
    lev=[{0:tuple(range(n))}]
    while True:
        nxt={}
        cov={}
        for f,par in lev[-1].items():
            for i,(u,v) in enumerate(E):
                if par[u]!=par[v]:
                    a,b=par[u],par[v]; q=tuple(a if x==b else x for x in par)
                    g=closure(q)
                    if g not in nxt: nxt[g]=q
        if not nxt: break
        lev.append(nxt)
    return [sorted(l) for l in lev]
def hvec(levels,ne,useD=True):
    r=len(levels)-1; idx=[{f:i for i,f in enumerate(l)} for l in levels]
    C=np.ones((1,1),dtype=np.int64); h=[1]
    for j in range(r,0,-1):
        X=levels[j-1]; Y=levels[j]
        # for each x and atom a: y=x v a ; find covers
        ya=np.full((len(X),ne),-1)
        for i,x in enumerate(X):
            rest=((1<<ne)-1)&~x
            # covers of x partition the rest
            for y in Y:
                if x&~y==0:
                    d=y&~x
                    for a in range(ne):
                        if d>>a&1: ya[i,a]=idx[j][y]
        rows=[]
        Dm=np.zeros((C.shape[0],len(X)),dtype=np.int64)
        for a in range(ne):
            v=np.zeros((C.shape[0],len(X)),dtype=np.int64); ok=ya[:,a]>=0
            v[:,ok]=C[:,ya[ok,a]]; rows.append(v); Dm+=v
        if useD:
            s=np.array([pow(int((ya[i]>=0).sum()),P-2,P) for i in range(len(X))],dtype=np.int64)
            rows.append(Dm%P*s%P)
        C=rowspace(np.concatenate(rows)); h.append(C.shape[0])
    return h
def dsum(L1,n1,L2):
    r=len(L1)+len(L2)-2; out=[[] for _ in range(r+1)]
    for i,a in enumerate(L1):
        for j,b in enumerate(L2):
            out[i+j]+= [x|(y<<n1) for x in a for y in b]
    return out
def report(name,L,ne):
    h=hvec(L,ne); h0=hvec(L,ne,False); d=[a-b for a,b in zip(h,h0)]; r=len(h)-1
    lc=all(h[k]**2>=h[k-1]*h[k+1] for k in range(1,r))
    pk=False;uni=True
    for k in range(1,r+1):
        if d[k]<d[k-1]: pk=True
        if d[k]>d[k-1] and pk: uni=False
    if not lc or not uni: print('**** BAD',name,'lc',lc,'uni',uni,h,h0,d,flush=True)
    return h,h0,d
if __name__=="__main__":
    K5=flats_graphic(5,list(itertools.combinations(range(5),2)))
    print(report('K5',K5,10))
    base={}
    def U(r,n):
        return [[sum(1<<i for i in c) for c in itertools.combinations(range(n),k)] for k in range(r)]+[[(1<<n)-1]]
    base['pt']=(U(1,1),1)
    for r,n in [(2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5),(4,6)]: base['U%d,%d'%(r,n)]=(U(r,n),n)
    base['K4']=(flats_graphic(4,list(itertools.combinations(range(4),2))),6)
    base['K4-e']=(flats_graphic(4,list(itertools.combinations(range(4),2))[:-1]),5)
    # Fano, P3(3)-like lines
    F=[0b0000111,0b0011001,0b0101010,0b1001100&0x7f,0b0110100,0b1010010,0b1100001]
    base['K5']=(K5,10)
    for m in (2,3,4):
        for c in itertools.combinations_with_replacement(sorted(base),m):
            ne=sum(base[x][1] for x in c); r=sum(len(base[x][0])-1 for x in c)
            if ne>15 or r>8: continue
            W=1
            L,n=base[c[0]]
            for x in c[1:]: L=dsum(L,n,base[x][0]); n+=base[x][1]
            if max(map(len,L))>350: continue
            res=report(c,L,n)
            if m==2: print(c,res,flush=True)
    print('done sums',flush=True)
    random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
    while True:
        n=random.choice([5,6,7,7,8]); 
        alle=list(itertools.combinations(range(n),2)); m=random.randint(n,min(len(alle),14)); E=random.sample(alle,m)
        G=nx.Graph(E)
        if G.number_of_nodes()<n or not nx.is_connected(G): continue
        L=flats_graphic(n,E)
        if max(map(len,L))>350: continue
        report(E,L,m)
