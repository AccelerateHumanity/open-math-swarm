"""Flag-algebra data on N=7 for the F_57 problem.  Everything is integer counts.
For each graph H on 7 vertices and type tau (k=1,3,5 vertices) we count triples
(theta,A,B): theta injective [k]->V(H) inducing tau, A|B an ordered split of the
remaining 7-k vertices into halves, giving flags (i,j).  D[tau][H] = {(i,j):count}, i<=j
stored once with the count of the symmetric matrix entry (i,j) (=entry (j,i))."""
import itertools, pickle, sys
from itertools import combinations, permutations
N=7
F_EDGES=[(0,1),(0,3),(0,4),(0,5),(1,4),(1,5),(4,5)]
def canon_all(n):
    """dict mask->canonical index, list of representative masks, for all graphs on n vertices"""
    pairs=list(combinations(range(n),2)); pi={p:i for i,p in enumerate(pairs)}
    m=len(pairs)
    gens=[]
    for a in range(n-1):
        p=list(range(n)); p[a],p[a+1]=p[a+1],p[a]
        gens.append([pi[tuple(sorted((p[x],p[y])))] for x,y in pairs])
    lab=[-1]*(1<<m); reps=[]
    def ap(g,M):
        r=0
        while M:
            b=M&-M; r|=1<<g[b.bit_length()-1]; M^=b
        return r
    for M in range(1<<m):
        if lab[M]<0:
            k=len(reps); reps.append(M); lab[M]=k; st=[M]
            while st:
                x=st.pop()
                for g in gens:
                    y=ap(g,x)
                    if lab[y]<0: lab[y]=k; st.append(y)
    return pairs,pi,lab,reps
def build():
    pairs,pi,lab7,reps7=canon_all(7)
    p6,pi6,lab6,reps6=canon_all(6)
    fidx=lab6[sum(1<<pi6[e] for e in F_EDGES)]
    adjs=[]
    for M in reps7:
        A=[[0]*7 for _ in range(7)]
        for i,(x,y) in enumerate(pairs):
            if M>>i&1: A[x][y]=A[y][x]=1
        adjs.append(A)
    target=[]   # number of 6-subsets inducing F (out of 7)
    for A in adjs:
        c=0
        for v in range(7):
            vs=[x for x in range(7) if x!=v]
            M=sum(1<<i for i,(x,y) in enumerate(p6) if A[vs[x]][vs[y]])
            c+= lab6[M]==fidx
        target.append(c)
    types=[]
    for k in (1,3,5):
        pk,pik,labk,repsk=canon_all(k)
        for t in repsk:
            types.append((k,t))
    tid={kt:i for i,kt in enumerate(types)}
    flags=[{} for _ in types]   # canonical key -> index ; key=(unordered pattern)
    D=[[None]*len(adjs) for _ in types]
    for h,A in enumerate(adjs):
        cnt=[{} for _ in types]
        for k in (1,3,5):
            s=(7-k)//2
            pk=list(combinations(range(k),2))
            for th in permutations(range(7),k):
                M=0
                for i,(x,y) in enumerate(pk):
                    if A[th[x]][th[y]]: M|=1<<i
                t=tid.get((k,M))
                if t is None: continue
                rest=[v for v in range(7) if v not in th]
                nb={v:sum(A[v][th[i]]<<i for i in range(k)) for v in rest}
                fl={}
                for S in combinations(rest,s):
                    best=None
                    for q in permutations(S):
                        key=(tuple(nb[v] for v in q),tuple(A[q[a]][q[b]] for a,b in combinations(range(s),2)))
                        if best is None or key<best: best=key
                    fl[S]=flags[t].setdefault(best,len(flags[t]))
                for S in fl:
                    T=tuple(v for v in rest if v not in S)
                    i,j=fl[S],fl[T]
                    if i<=j: cnt[t][i,j]=cnt[t].get((i,j),0)+1
        for t in range(len(types)): D[t][h]=cnt[t]
    flags=[sorted(f,key=f.get) for f in flags]
    norm={k:len(list(permutations(range(7),k)))*len(list(combinations(range(7-k),(7-k)//2))) for k in (1,3,5)}
    return dict(adjs=adjs,target=target,types=types,flags=flags,D=D,norm=norm)
if __name__=="__main__":
    d=build(); pickle.dump(d,open(sys.argv[1],"wb"))
    print(len(d['adjs']),[len(f) for f in d['flags']],sum(map(bool,d['target'])))
