import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl, itertools
from math import cos,pi
from pan import beta
def block(m,n,cols):
    k=len(cols); st=list(itertools.permutations(range(1,n+1),k)); ix={s:i for i,s in enumerate(st)}; I=[];J=[];V=[]
    for s in st:
        j=ix[s]
        for i in range(1,n+1):
            h=sum(a for p,a in zip(s,cols) if p<=i); t=tuple(i+1-p if p<=i else p for p in s)
            I.append(ix[t]);J.append(j);V.append(2*cos(2*pi*h/m))
    A=sp.csr_matrix((V,(I,J)),shape=(len(st),)*2)
    return 2*n-sl.eigsh(A,k=1,which='LA',tol=1e-9)[0][0]
if __name__=="__main__":
    for m in (6,7,8,9,10,12):
        for n in (5,8,10,12,14,17,20,25,30,40,50): print(m,n,'beta %.5f'%beta(m,n),'two(1,-1) %.5f'%block(m,n,(1,-1)),flush=True)
    print('three/four')
    for m in (6,7,8,9):
        for n in (5,6,7,8,10,12,15): 
            print(m,n,'%.5f'%beta(m,n),{c:round(block(m,n,c),5) for c in [(1,1,-1),(1,1,-2),(1,-1,m//2)]},'(1,1,-1,-1) %.5f'%block(m,n,(1,1,-1,-1)) if n<=10 else '',flush=True)
