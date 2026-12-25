"""Independent brute check on one component (x=1): directed P4 (H = directed triangle) and stars, dense matrices."""
import numpy as np
def host(P,b,Q,al,ep):
    V=[];
    for g in range(3):
        V+=[('X',g,p,v) for p in range(1,P+1) for v in range(1,b+1)]
        V+=[('S',g,r,0) for r in range(1,P+2)]+[('A',g,v,0) for v in range(1,b+1)]+[('E',g,j,0) for j in range(1,b+1)]
    ty=[{'X':v[1],'S':al(v[1])%3,'A':al(v[1])%3,'E':ep(v[1])%3}[v[0]] for v in V]
    def j(a,c):
        if a[0]>c[0]: a,c=c,a   # order A<E<S<X
        s=a[0]+c[0]; same=a[1]==c[1]
        if s=='XX': return True
        if s=='AX': return not(same and a[2]==c[3])
        if s=='EX': return True
        if s=='SX':
            if not same: return True
            p,r=c[2],a[2]; return r<=p if p<=P//2 else r>=P+2-p
        if s=='AE': return same and c[2]<=a[2]
        if s=='ES': return same and a[2]<=c[2]*Q
        return False
    n=len(V); A=np.zeros((n,n))
    for i in range(n):
        for k in range(n):
            if (ty[k]-ty[i])%3==1 and j(V[i],V[k]): A[i,k]=1
    return V,A
def p4(A):
    n=len(A); o=np.ones(n); f=[o]; bk=[o]
    for _ in range(3): f.append(A.T@f[-1]); bk.append(A@bk[-1])
    c=np.einsum('ij,ji->i',A@A,A)          # directed triangles through v (rooted)
    # non-injective homs: closed 3-walks a=d. image contains v: each cyclic triangle gives 3 homs
    return sum(f[i]*bk[3-i] for i in range(4))-3*c
def star3(A):
    d=A.sum(1); return d*(d-1)*(d-2)+3*(A.T@((d-1)*(d-2)))
def chk(V,t,P,b):
    T={v:x for v,x in zip(V,t)}; r={'E':0,'A':0,'S':0,'same':0,'lev':0}
    for g in range(3):
        for j in range(1,b): r['E']+=T['E',g,j,0]<=T['E',g,j+1,0]; r['A']+=T['A',g,j,0]>=T['A',g,j+1,0]
        for s in range(1,P+1): r['S']+=T['S',g,s,0]>=T['S',g,s+1,0]
        M=np.array([[T['X',g,p,v] for v in range(1,b+1)] for p in range(1,P+1)])
        r['same']+=int((np.diff(M,axis=1)>=0).sum()); r['lev']+=int((M[1:].min(1)<=M[:-1].max(1)).sum())
    return {k:int(v) for k,v in r.items()}
for P,b,Q in [(4,40,8),(4,100,8),(6,60,8),(8,60,6)]:
    V,A=host(P,b,Q,lambda g:g+1,lambda g:g+2); print('P4',P,b,Q,chk(V,p4(A),P,b),flush=True)
    V,A=host(P,b,Q,lambda g:g-1,lambda g:g); print('outstar3',P,b,Q,chk(V,star3(A),P,b),flush=True)
