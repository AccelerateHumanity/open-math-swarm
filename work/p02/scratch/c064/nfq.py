# NF operator on Sym(A-x1)xSym(B-y1)-invariant complexes via count vectors (e,f,i,j): e=[x1 in S], f=[y1 in S], i=|S cap A'|, j=|S cap B'|
import numpy as np, sys
def run(n,m,maxt=200):
    shape=(2,2,n,m)
    E,F,I,Jm=np.indices(shape)
    size=E+F+I+Jm
    # dumbbell complex: faces = empty, vertices, edges of B_{n,m}
    def isface(e,f,i,j):
        s=e+f+i+j
        if s<=1: return True
        if s==2:
            return (e+i==2) or (f+j==2) or (e==1 and f==1)
        return False
    D0=np.vectorize(isface)(E,F,I,Jm)
    def facets(Dm):
        mx=Dm.copy()
        for ax in range(4):
            sl=[slice(None)]*4; sl[ax]=slice(0,-1)
            sl2=[slice(None)]*4; sl2[ax]=slice(1,None)
            mx[tuple(sl)] &= ~Dm[tuple(sl2)]
        return mx
    def delta(Dm):
        up=facets(Dm)
        # up-closure: cumulative OR along each axis
        for ax in range(4): up=np.logical_or.accumulate(up,axis=ax)
        return ~up
    D=D0; 
    for t in range(1,maxt):
        D=delta(D)
        if (D==D0).all(): return t
    return None
for n in range(3,int(sys.argv[1])):
    print(n,[ (m,run(n,m),n+m+2) for m in range(n,int(sys.argv[1]))],flush=True)
