# nilpotency index of [t_1,t_j] on words with given content, both actions (transpose), mod prime
import itertools, numpy as np, sys
P=1000003
def words(c):
    n=sum(c)
    def rec(c):
        if sum(c)==0: yield (); return
        for a in range(len(c)):
            if c[a]:
                d=list(c); d[a]-=1
                for w in rec(d): yield (a,)+w
    return list(rec(c))
def op(W,l):  # move letter at pos l to pos k>=l
    I={w:i for i,w in enumerate(W)}; n=len(W[0]); M=np.zeros((len(W),len(W)),dtype=np.int64)
    for w in W:
        for k in range(l-1,n):
            u=list(w); x=u.pop(l-1); u.insert(k,x); M[I[tuple(u)],I[w]]+=1
    return M
def idx(C):
    m=1; X=C%P
    ranks=[]
    while X.any(): m+=1; ranks.append(int(np.count_nonzero(X))); X=X@C%P
    return m
def parts(n,m=None):
    m=m or n
    if n==0: yield (); return
    for a in range(min(n,m),0,-1):
        for r in parts(n-a,a): yield (a,)+r
if __name__=="__main__":
    for n in range(3,9):
        for lam in parts(n):
            W=words(lam)
            if len(W)>900: continue
            T1=op(W,1); out=[]
            for j in range(2,n):
                T=op(W,j); C=T1@T-T@T1
                r=min(j-1,(n-j+1)//2)+1
                out.append(f"{idx(C)}/{r}")
            print(n,lam,*out)
    for n in range(9,13):
      for k in range(1,n//2+1):
        W=words((n-k,k))
        T1=op(W,1); out=[]
        for j in range(2,n):
            T=op(W,j); C=T1@T-T@T1
            r=min(j-1,(n-j+1)//2)+1
            out.append(f"{idx(C)}/{r}")
        print(n,(n-k,k),*out,flush=True)
