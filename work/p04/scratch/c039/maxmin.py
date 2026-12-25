import itertools,sys,numpy as np
# loopless nested matroids on [d]: chain of cyclic flats 0=F0<F1..<Fk (flats F_i with ranks) ; loopless => F0=empty.
# coloops = complement of F_k. ranks: 0<r1<r2.., 0< r_i-r_{i-1} < |F_i\F_{i-1}|; rank(S)=min_i (r_i+|S\F_i|)
def setcomps(els):
    els=list(els)
    if not els: yield []; return
    for k in range(1,len(els)+1):
        for A in itertools.combinations(els,k):
            rest=[e for e in els if e not in A]
            for r in setcomps(rest): yield [A]+r
def nested(d):
    out=[]
    def rec(rest,ch):
        out.append(list(ch))
        for k in range(2,len(rest)+1):
            for A in itertools.combinations(rest,k):
                r2=[e for e in rest if e not in A]
                for dr in range(1,k): rec(r2,ch+[(A,dr)])
    rec(list(range(d)),[]); return out
def rankmod(M,p=32003):
    M=M.astype(np.int64)%p; r=0;n,m=M.shape
    for c in range(m):
        nz=np.nonzero(M[r:,c])[0]
        if len(nz)==0: continue
        i=r+nz[0]
        if i!=r: M[[r,i]]=M[[i,r]]
        M[r]=M[r]*pow(int(M[r,c]),p-2,p)%p
        rows=np.nonzero(M[r+1:,c])[0]+r+1
        M[rows,c:]=(M[rows,c:]-np.outer(M[rows,c],M[r,c:]))%p
        r+=1
        if r==n: break
    return r
for d in range(int(sys.argv[2]) if len(sys.argv)>2 else 2,int(sys.argv[1])+1):
    N=nested(d); 
    R=np.zeros((len(N),1<<d),dtype=np.int8)
    pc=np.array([bin(x).count('1') for x in range(1<<d)])
    S=np.arange(1<<d)
    for i,ch in enumerate(N):
        F=0;r=0;best=pc.copy()
        for A,dr in ch:
            for e in A:F|=1<<e
            r+=dr
            best=np.minimum(best,r+pc[S&~F])
        R[i]=best
    # generic (orientation: later larger weight, maximise) : for each block B with top T: each minor (T u B)/T has only loops/coloops: rank(TuB)-rank(T) = number of nonloops e
    perms=list(itertools.permutations(range(d)))
    cols=[]
    for orient in ((0,) if d>6 else (0,1)):
        M=np.ones((len(N),len(perms)),dtype=np.int64)
        for j,p in enumerate(perms):
            bl=[[p[0]]]
            for x in p[1:]:
                if x>bl[-1][-1]: bl[-1].append(x)
                else: bl.append([x])
            seq=bl if orient==0 else bl[::-1]
            T=0;ok=np.ones(len(N),bool)
            for b in seq:
                U=T|sum(1<<e for e in b)
                nl=sum((R[:,T|1<<e]-R[:,T]).astype(int) for e in b)
                ok&=(nl==R[:,U]-R[:,T]); T=U
            M[:,j]=ok
        piv={};r2=0
        for row in M:
            v=int(''.join(map(str,row.tolist())),2)
            while v:
                h=v.bit_length()
                if h in piv: v^=piv[h]
                else: piv[h]=v;r2+=1;break
        print(d,len(N),"rank mod 2:",r2,flush=True)
        if r2==len(N): continue
        print(d,len(N),"orient",orient,"rank",rankmod(M.copy()),flush=True)
