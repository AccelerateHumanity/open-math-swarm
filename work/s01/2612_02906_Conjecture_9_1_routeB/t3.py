# lower bound b (s=1, s=2, Kostka), tabulated against depth e=N-max(l1,len), and max f by depth
from kron import *
from t1h import hstrips
from functools import lru_cache
import scipy.sparse as sp, pickle
def conj(l): return tuple(sum(1 for x in l if x>i) for i in range(l[0])) if l else ()
@lru_cache(None)
def H(n,k):
    A,_=P(n);B,ib=P(n-k);r=[];c=[]
    for i,x in enumerate(A):
        for e in hstrips(x,k): r.append(i);c.append(ib[e])
    return sp.csr_matrix((np.ones(len(r)),(r,c)),shape=(len(A),len(B)))
def hh(hs,v,n):  # h_{hs} * v, v in degree n
    for k in hs:
        if k: v=H(n+k,k)@v; n+=k
    return v
def mults(m,v,n):
    # Y = sum of s_nu, |nu|=2m-1, l(nu)<=4 : (s_{m,m-1})^{*2}
    from collections import Counter
    C=Counter()
    for (a,b),s in (((m,m-1),1),((m+1,m-2),-1)):
        for (c,d),t in (((m,m-1),1),((m+1,m-2),-1)):
            for x in range(min(a,c)+1):
                M=(x,a-x,c-x,b-c+x)
                if min(M)>=0: C[tuple(sorted((y for y in M if y),reverse=True))]+=s*t
    return sum(c*hh(h,v,n) for h,c in C.items() if c)
if __name__=="__main__":
    b={1:np.array([1.]),2:np.array([1.,1.,1.])}
    for m in range(3,int(sys.argv[1])+1):
        N=m*(m+1)//2; L,ix=P(N)
        k=np.array([1.])
        for j in range(1,m+1): k=hh((j,),k,j*(j-1)//2)
        K=np.array([k[ix[conj(l)]] for l in L])
        s1=hh((m,),b[m-1],N-m); s2=mults(m,b[m-2],N-2*m+1)
        b[m]=np.maximum(np.maximum(K,s1),s2)
        g,f=G(m) if m<8 else ({},{})
        D={}
        for i,l in enumerate(L):
            e=N-max(l[0],len(l)); D.setdefault(e,[]).append((b[m][i],l))
        print('m',m)
        for e in sorted(D):
            lo=min(D[e]); mf=max((f[l] for _,l in D[e]),default=0) if f else -1; mg=min(g[l] for _,l in D[e]) if g else -1
            print('  e',e,'min b',lo,'min g',mg,'max f',mf)
        if f: print(' viol b<=f, f>0:',[l for i,l in enumerate(L) if f[l] and b[m][i]<=f[l]], 'b>g', sum(b[m][i]>g[l] for i,l in enumerate(L)))
        sys.stdout.flush()
